typedef long long refine_index;

/* values[0] is the key on input and the 0/1 result on output. */
void linear_search(unsigned *values, refine_index n) {
    if (n > 0) {
        unsigned key = values[0];
        unsigned found = 0;
        for (refine_index i = 1; i < n; ++i) {
            if (values[i] == key)
                found = 1;
        }
        values[0] = found;
    }
}
