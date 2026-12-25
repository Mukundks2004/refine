void bubble_sort(unsigned *values, unsigned length)
{
    for (unsigned end = length; end > 1; --end) {
        for (unsigned i = 1; i < end; ++i) {
            if (values[i - 1] > values[i]) {
                unsigned tmp = values[i - 1];
                values[i - 1] = values[i];
                values[i] = tmp;
            }
        }
    }
}
