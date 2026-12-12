pragma circom 2.1.6;

template ConstrainedMul() {
    signal input x;
    signal input y;
    signal output out;

    out <== x * y;
}

component main = ConstrainedMul();
