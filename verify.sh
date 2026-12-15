#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ $# -gt 1 || ( $# -eq 1 && "$1" != --staged ) ]]; then
  echo 'Usage: bash verify.sh [--staged]' >&2
  exit 2
fi
if [[ $# -eq 1 ]]; then
  export LEAN_NUM_THREADS=1
  for target in \
    BscFeedbackReliability.Analytics \
    BscFeedbackReliability.ThreeMessage \
    BscFeedbackReliability.Converse \
    BscFeedbackReliability \
    FeedbackListDecoding.CapacityConverse \
    FeedbackListDecoding.HybridListPotential \
    FeedbackListDecoding.RandomNoise \
    FeedbackListDecoding \
    G5.BSCL.Converse \
    G5.BSCL.Achievability \
    G5.BSCL.Maximal \
    G5.Qary.Code \
    G5.Qary.Quotas \
    G5.Qary.Variational
  do
    lake --wfail build "+$target"
  done
fi
lake --wfail build
lake env lean -j1 -DwarningAsError=true Audit.lean
lake env lean -j1 -DwarningAsError=true --run Replay.lean G5
