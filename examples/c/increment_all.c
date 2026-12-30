typedef long long refine_index;

void increment_all(unsigned *values, refine_index n)
{
    for (refine_index i = 0; i < n; ++i) {
        values[i] = values[i] + 1;
    }
}
