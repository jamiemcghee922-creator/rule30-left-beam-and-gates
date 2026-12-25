#!/bin/bash
# Reproduce the Rule 30 beam-shift investigation ().
set -e
cd "$(dirname "$0")/scripts"
python3 check_engine.py | tee ../data/check_engine.txt
python3 structure_checks.py > /dev/null
python3 scan_cells.py 1500 > /dev/null
python3 sample_gates.py > /dev/null
python3 make_figures.py
echo "--- structure_checks ---"; cat ../data/structure_checks.txt
echo "--- scan_cells ---"; cat ../data/scan_cells_T1500.txt
echo "--- sample_gates ---"; cat ../data/sample_gates_T4000.txt
