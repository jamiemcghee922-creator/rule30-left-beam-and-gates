#!/bin/bash
# Reproduce the computations and figures for the private Rule 30 beam-memory report.
set -e
cd "$(dirname "$0")/scripts"
python3 check_engine.py
python3 sample_trapped.py 4000 > ../data/sample_trapped_T4000.txt
python3 untrapped_check.py 4000 > ../data/untrapped_check_T4000.txt
python3 shift_boundary.py 6000 > ../data/shift_boundary_T6000.txt
python3 right_strip.py 8000 > ../data/right_strip_T8000.txt
python3 interior_density.py > ../data/interior_density_T4000.txt
python3 explore24.py > ../data/channel_neighbours_T4000.txt
python3 untrapped_interior.py > ../data/untrapped_interior_T4000.txt
python3 explore17.py > ../data/explore17_directions_T4000.txt
python3 explore18.py > ../data/explore18_right_shift_T6000.txt
python3 make_figures.py
echo "run_all finished"
