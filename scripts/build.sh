#!/bin/bash
# A memory-safe build of the whole project.
#
# `lake build` starts one `lean` process per module and has no parallelism limit, so building the
# ~1750 certificate modules in one go needs far more RAM than a 16 GB machine has.  This script
# builds the modules in small batches, waiting for free memory before each batch, and builds the
# aggregates (which import everything) last.
#
# Usage: scripts/build.sh [BATCH] [MINMEM_MB]
#   BATCH      modules per `lake build` call          (default 3)
#   MINMEM_MB  free memory required before a batch    (default 5000)
#   ONLY       optional glob of modules to build      (default: all of them)
#   LOG        log file                               (default /tmp/build.log)
set -u
cd "$(dirname "$0")/.." || exit 1
BATCH=${1:-3}
MINMEM=${2:-5000}
LOG=${LOG:-/tmp/build.log}
ONLY=${ONLY:-'Sec27_*'}

# The aggregates import everything; they are built at the end, one at a time.
aggregates="Sec27_Bases Sec27_Main Sec27_Small Sec27_AxiomCheck"

mapfile -t mods < <(ls Erdos124/Paper/${ONLY}.lean 2>/dev/null |
  sed 's|Erdos124/Paper/||; s|\.lean$||' | grep -vxF -f <(printf '%s\n' $aggregates))

n=${#mods[@]}
echo "building $n modules in batches of $BATCH (log: $LOG)"
: > "$LOG"
i=0
fails=0
while [ $i -lt $n ]; do
  batch=()
  for ((j = 0; j < BATCH && i < n; j++, i++)); do
    batch+=("Erdos124.Paper.${mods[$i]}")
  done
  while [ "$(awk '/MemAvailable/{print int($2/1024)}' /proc/meminfo)" -lt "$MINMEM" ]; do
    sleep 15
  done
  s=$(date +%s)
  if out=$(lake build "${batch[@]}" 2>&1); then
    echo "ok [$i/$n] ${batch[*]} ($(( $(date +%s) - s ))s)" >> "$LOG"
  else
    fails=$((fails + 1))
    echo "FAIL [$i/$n] ${batch[*]} ($(( $(date +%s) - s ))s)" >> "$LOG"
    echo "$out" | tail -20 >> "$LOG"
  fi
done

for m in $aggregates; do
  [ -f "Erdos124/Paper/$m.lean" ] || continue
  while [ "$(awk '/MemAvailable/{print int($2/1024)}' /proc/meminfo)" -lt "$MINMEM" ]; do
    sleep 15
  done
  s=$(date +%s)
  if out=$(lake build "Erdos124.Paper.$m" 2>&1); then
    echo "ok aggregate $m ($(( $(date +%s) - s ))s)" >> "$LOG"
  else
    fails=$((fails + 1))
    echo "FAIL aggregate $m ($(( $(date +%s) - s ))s)" >> "$LOG"
    echo "$out" | tail -20 >> "$LOG"
  fi
done

lake build Erdos124 >> "$LOG" 2>&1 || { fails=$((fails + 1)); echo "FAIL Erdos124" >> "$LOG"; }
echo "done: $fails failure(s)" | tee -a "$LOG"
exit $((fails > 0))
