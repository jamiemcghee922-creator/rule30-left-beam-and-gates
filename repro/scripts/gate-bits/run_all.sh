#!/bin/bash
# Reproduce the Rule 30 gate-bit investigation ().
set -e
cd "$(dirname "$0")/scripts"
python3 check_engine.py | tee ../data/check_engine.txt
python3 gate_local.py > /dev/null
python3 candidate_rules.py > /dev/null
python3 make_figures.py
echo "--- gate_local ---"; cat ../data/gate_local.txt
echo "--- candidate_rules ---"; cat ../data/candidate_rules.txt
