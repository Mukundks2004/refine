typedef long long refine_index;

void feasibility_bubble_sort(unsigned *values, refine_index n)
{
    for (refine_index pass = 0; pass < n - 1; ++pass) {
        for (refine_index i = 1; i < n - pass; ++i) {
            if (values[i] < values[i - 1]) {
                unsigned tmp = values[i - 1];
                values[i - 1] = values[i];
                values[i] = tmp;
            }
        }
    }
}

void feasibility_prefix_sum(unsigned *values, refine_index n)
{
    for (refine_index i = 1; i < n; ++i) {
        values[i] = values[i - 1] + values[i];
    }
}
