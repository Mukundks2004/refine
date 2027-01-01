typedef long long refine_index;

int linear_search(const unsigned *values, refine_index n, unsigned key) {
    for (refine_index i = 0; i < n; ++i) {
        if (values[i] == key)
            return 1;
    }
    return 0;
}
