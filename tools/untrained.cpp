// Writes the prover's tables as they are before any training: simple scores for shapes and no opinion about who wins.
// tools/compare.py uses them to measure what the training is worth.
//
//   g++ -std=c++20 -O2 -Isrc -o build/untrained tools/untrained.cpp && build/untrained build/untrained.net
#include "net.hpp"
int main(int argc, char** argv) { if (argc == 2) gp::Net().save(argv[1]); return argc == 2 ? 0 : 1; }
