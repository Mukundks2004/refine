struct Pair {
    unsigned left;
    unsigned right;
};

static const struct Pair pairs[] = {{4, 5}, {8, 9}};

__attribute__((noinline))
static unsigned pair_sum(const struct Pair *p)
{
    return p->left + p->right;
}

unsigned struct_array(unsigned index)
{
    struct Pair value = pairs[index & 1];
    return pair_sum(&value);
}
