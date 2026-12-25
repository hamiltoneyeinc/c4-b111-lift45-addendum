#include <ctype.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum {
    C1_COUNT = 78, C1_VERTICES = 45, C1_DEGREE = 12,
    C1_EDGES = 270, C1_PAIRS = 990,
    C2_COUNT = 1176, C2_VERTICES = 20, C2_EDGES = 90,
    C2_PAIRS = 190, C2_DOUBLE_EDGES = 10, TREE_EDGES = C2_VERTICES - 1,
    C2_GAUGED_ROWS = C2_PAIRS + TREE_EDGES
};

typedef unsigned char Digit;

typedef struct {
    int u, v;
} Edge;

static FILE *input;
static int line_number;
static char line[4096];
static const char *fields[7];

static void require(int condition, const char *message)
{
    if (!condition) {
        fprintf(stderr, "certificate line %d: %s\n", line_number, message);
        exit(EXIT_FAILURE);
    }
}

static int read_record(void)
{
    size_t length = 0;
    int c, count = 0;

    ++line_number;
    while ((c = fgetc(input)) != EOF && c != '\n') {
        require(c != '\0' && length < sizeof line - 1, "invalid record line");
        line[length++] = (char)c;
    }
    require(!ferror(input), "certificate read failed");
    line[length] = '\0';

    char *next = line;
    while (*next) {
        while (isspace((unsigned char)*next))
            ++next;
        if (!*next)
            break;
        require(count < (int)(sizeof fields / sizeof fields[0]), "extra fields");
        fields[count++] = next;
        while (*next && !isspace((unsigned char)*next))
            ++next;
        if (*next)
            *next++ = '\0';
    }
    require(count > 0, "missing record");
    return count;
}

static int read_decimal(const char **next, int limit)
{
    int value = 0;

    require(**next >= '0' && **next <= '9', "expected a decimal integer");
    do {
        value = 10 * value + (**next - '0');
        require(value <= limit, "integer out of range");
        ++*next;
    } while (**next >= '0' && **next <= '9');
    return value;
}

static int read_integer(const char *token, int limit)
{
    int value = read_decimal(&token, limit);
    require(*token == '\0', "invalid integer");
    return value;
}

static void read_digits(const char *token, Digit *values, size_t count,
                        int largest)
{
    require(strlen(token) == count, "incorrect vector length");
    for (size_t i = 0; i < count; ++i) {
        int value = token[i] - '0';
        require(value >= 0 && value <= largest, "digit out of range");
        values[i] = (Digit)value;
    }
}

static void read_columns(const char *tag, int dimension, int length,
                         Digit columns[][length], int prime)
{
    for (int p = 0; p < dimension; ++p) {
        require(read_record() == 2, "incorrect kernel column field count");
        require(strcmp(fields[0], tag) == 0, "invalid kernel column tag");
        read_digits(fields[1], columns[p], length, prime - 1);
    }
}

static int dot(const Digit *a, const Digit *b, int length)
{
    int sum = 0;
    for (int i = 0; i < length; ++i)
        sum += a[i] * b[i];
    return sum;
}

static int rank(int rows, int cols, Digit matrix[][cols], int prime)
{
    int pivots = 0;
    for (int c = 0; c < cols && pivots < rows; ++c) {
        int pivot = pivots;
        while (pivot < rows && matrix[pivot][c] == 0)
            ++pivot;
        if (pivot == rows)
            continue;
        for (int j = c; j < cols; ++j) {
            Digit entry = matrix[pivot][j];
            matrix[pivot][j] = matrix[pivots][j];
            matrix[pivots][j] = entry;
        }
        for (int r = pivots + 1; r < rows; ++r) {
            /* In F2 and F3 each nonzero pivot is its own inverse. */
            int factor = matrix[r][c] * matrix[pivots][c] % prime;
            if (factor == 0)
                continue;
            for (int j = c; j < cols; ++j)
                matrix[r][j] = (matrix[r][j] + prime * (prime - 1)
                                - factor * matrix[pivots][j]) % prime;
        }
        ++pivots;
    }
    return pivots;
}

static void verify_kernel(int rows, int cols, Digit matrix[][cols],
                          int dim, Digit columns[][cols], int prime)
{
    for (int p = 0; p < dim; ++p)
        for (int r = 0; r < rows; ++r)
            require(dot(matrix[r], columns[p], cols) % prime == 0,
                    "kernel column is outside the kernel");
    int basis_rank = rank(dim, cols, columns, prime);
    require(basis_rank == dim && rank(rows, cols, matrix, prime) + basis_rank == cols,
            "kernel columns do not form a full basis");
}

static void verify_dual(int rows, int cols, Digit matrix[][cols],
                        const Digit *dual, const Digit *target, int prime)
{
    for (int c = 0; c < cols; ++c) {
        int sum = 0;
        for (int r = 0; r < rows; ++r)
            sum += matrix[r][c] * dual[r];
        require(sum % prime == (target ? target[c] : 0), "dual matrix product mismatch");
    }
}

static int compare_digits(const void *a, const void *b)
{
    return *(const Digit *)a - *(const Digit *)b;
}

static void c1_signature(Digit a[][C1_VERTICES], Digit signature[C1_VERTICES])
{
    for (int v = 0; v < C1_VERTICES; ++v) {
        int neighbors[C1_DEGREE], degree = 0, triangles = 0;
        require(a[v][v] == 0, "SRG diagonal is nonzero");
        for (int u = 0; u < C1_VERTICES; ++u) {
            require(a[v][u] == a[u][v], "SRG is asymmetric");
            if (a[v][u]) {
                require(degree < C1_DEGREE, "SRG degree exceeds 12");
                neighbors[degree++] = u;
            }
        }
        /* Symmetric binary entries make this degree the diagonal of A^2. */
        require(degree == C1_DEGREE, "SRG degree is below 12");
        for (int i = 0; i < degree; ++i)
            for (int j = i + 1; j < degree; ++j)
                for (int k = j + 1; k < degree; ++k)
                    triangles += a[neighbors[i]][neighbors[j]]
                                 * a[neighbors[i]][neighbors[k]]
                                 * a[neighbors[j]][neighbors[k]];
        signature[v] = (Digit)triangles;
    }
    qsort(signature, C1_VERTICES, sizeof signature[0], compare_digits);
}

static void c1_matrices(Digit a[][C1_VERTICES], Digit e[][C1_EDGES],
                        int f[][4])
{
    int edge_index[C1_VERTICES][C1_VERTICES] = {{0}};
    int edges = 0, row = 0;

    for (int i = 0; i < C1_VERTICES; ++i)
        for (int j = i + 1; j < C1_VERTICES; ++j)
            if (a[i][j]) {
                edge_index[i][j] = edge_index[j][i] = edges;
                ++edges;
            }
    require(edges == C1_EDGES, "incorrect SRG edge count");

    for (int i = 0; i < C1_VERTICES; ++i)
        for (int j = i + 1; j < C1_VERTICES; ++j, ++row) {
            int common = 0;
            for (int t = 0; t < C1_VERTICES; ++t) {
                if (!a[i][t] || !a[j][t])
                    continue;
                int left = edge_index[i][t], right = edge_index[j][t];
                e[row][left] = 1;
                e[row][right] = 2;
                /* The first two neighbors supply F's +, -, -, + entries. */
                if (common < 2) {
                    f[row][2 * common] = left;
                    f[row][2 * common + 1] = right;
                }
                ++common;
            }
            require(common == 3, "SRG common-neighbor count is not 3");
        }
}

static int verify_case1(Digit signatures[][C1_VERTICES], int index)
{
    int count = read_record();
    int linear = strcmp(fields[0], "C1_LIN") == 0;
    require(count == 5 && (linear || strcmp(fields[0], "C1_QUAD") == 0),
            "invalid Case-1 record");
    int parameter = read_integer(fields[2], linear ? C1_PAIRS - 1 : C1_EDGES);
    Digit a[C1_VERTICES][C1_VERTICES], dual[C1_PAIRS];
    read_digits(fields[3], (Digit *)&a, sizeof a, 1);
    read_digits(fields[4], dual, C1_PAIRS, 2);

    c1_signature(a, signatures[index]);
    for (int r = 0; r < index; ++r)
        require(memcmp(signatures[r], signatures[index], C1_VERTICES) != 0,
                "duplicate SRG K4 signature");
    Digit e[C1_PAIRS][C1_EDGES] = {{0}};
    int f[C1_PAIRS][4];
    c1_matrices(a, e, f);
    if (linear) {
        Digit target[C1_EDGES] = {0};
        const int *terms = f[parameter];
        target[terms[0]] = target[terms[3]] = 1;
        target[terms[1]] = target[terms[2]] = 2;
        verify_dual(C1_PAIRS, C1_EDGES, e, dual, target, 3);
    } else {
        int dim = parameter, weight = 0;
        Digit kernel[C1_EDGES][C1_EDGES], fk[C1_EDGES][C1_PAIRS];
        read_columns("C1_KCOL", dim, C1_EDGES, kernel, 3);
        for (int r = 0; r < C1_PAIRS; ++r)
            weight += dual[r];
        require(weight % 3 == 1, "incorrect Case-1 quadratic dual sum");
        for (int p = 0; p < dim; ++p)
            for (int r = 0; r < C1_PAIRS; ++r)
                fk[p][r] = (6 + kernel[p][f[r][0]] - kernel[p][f[r][1]]
                              - kernel[p][f[r][2]] + kernel[p][f[r][3]]) % 3;
        for (int p = 0; p < dim; ++p)
            for (int q = p; q < dim; ++q) {
                int sum = 0;
                for (int r = 0; r < C1_PAIRS; ++r)
                    sum += fk[p][r] * fk[q][r] * dual[r];
                require(sum % 3 == 0, "Case-1 quadratic dual product is nonzero");
            }
        verify_kernel(C1_PAIRS, C1_EDGES, e, dim, kernel, 3);
    }
    return linear;
}

static void c2_matrix(Digit h[][C2_VERTICES], Edge ones[], Edge twos[],
                      Digit m4[][C2_EDGES], Digit rhs[])
{
    int single = 0, doubled = 0, row = 0;
    for (int i = 0; i < C2_VERTICES; ++i) {
        require(h[i][i] == 0 && dot(h[i], h[i], C2_VERTICES) == 13,
                "invalid packing diagonal or diagonal square");
        for (int j = i + 1; j < C2_VERTICES; ++j, ++row) {
            require(h[i][j] == h[j][i], "packing matrix is asymmetric");
            int square = dot(h[i], h[j], C2_VERTICES);
            require(square == (i / 4 == j / 4 ? 4 : 6), "incorrect packing square");
            rhs[row] = square / 2 % 2;
            if (h[i][j] == 1) {
                require(single < C2_EDGES, "too many packing 1-edges");
                ones[single++] = (Edge){i, j};
            } else if (h[i][j] == 2) {
                require(doubled < C2_DOUBLE_EDGES, "too many packing 2-edges");
                twos[doubled++] = (Edge){i, j};
            }
        }
    }
    require(single == C2_EDGES && doubled == C2_DOUBLE_EDGES, "incorrect packing edge counts");
    row = 0;
    for (int i = 0; i < C2_VERTICES; ++i)
        for (int j = i + 1; j < C2_VERTICES; ++j, ++row)
            for (int e = 0; e < C2_EDGES; ++e) {
                int a = ones[e].u, b = ones[e].v;
                int coefficient = (j == b ? h[i][a] : 0) + (j == a ? h[i][b] : 0)
                                + (i == a ? h[b][j] : 0) + (i == b ? h[a][j] : 0);
                m4[row][e] = coefficient % 2;
            }
}

static int root(const int *parent, int vertex)
{
    while (parent[vertex] != vertex)
        vertex = parent[vertex];
    return vertex;
}

static void append_gauge(const char *tree, const Edge ones[], Digit m4[][C2_EDGES])
{
    int parent[C2_VERTICES];
    for (int v = 0; v < C2_VERTICES; ++v)
        parent[v] = v;

    for (int t = 0; t < TREE_EDGES; ++t) {
        int u = read_decimal(&tree, C2_VERTICES - 1);
        require(*tree == '-', "invalid tree edge separator");
        ++tree;
        int v = read_decimal(&tree, C2_VERTICES - 1);
        require(u < v && *tree == (t + 1 == TREE_EDGES ? '\0' : ','),
                "invalid tree edge ordering or count");
        if (*tree)
            ++tree;
        int edge = 0;
        while (edge < C2_EDGES && (ones[edge].u != u || ones[edge].v != v))
            ++edge;
        require(edge < C2_EDGES, "tree edge is outside the packing 1-edges");
        int u_root = root(parent, u), v_root = root(parent, v);
        require(u_root != v_root, "cycle in gauge tree");
        parent[u_root] = v_root;
        m4[C2_PAIRS + t][edge] = 1;
    }
    /* Each of the 19 successful unions merges two components on 20 vertices. */
}

static void negate_edge(int s[][C2_VERTICES], Edge edge)
{
    s[edge.u][edge.v] = s[edge.v][edge.u] = -s[edge.u][edge.v];
}

static void negate_column(int s[][C2_VERTICES], const Edge ones[],
                          const Digit column[])
{
    for (int e = 0; e < C2_EDGES; ++e)
        if (column[e])
            negate_edge(s, ones[e]);
}

static int f8_dual(int s[][C2_VERTICES], const Digit dual[])
{
    int parity = 0, row = 0;
    for (int i = 0; i < C2_VERTICES; ++i)
        for (int j = i + 1; j < C2_VERTICES; ++j, ++row) {
            int square = 0;
            for (int t = 0; t < C2_VERTICES; ++t)
                square += s[i][t] * s[t][j];
            require(square % 4 == 0, "signed packing square is not divisible by 4");
            parity ^= dual[row] * ((square % 8 + 8) % 8 / 4);
        }
    return parity;
}

static int verify_case2(void)
{
    int count = read_record();
    int mod4 = strcmp(fields[0], "C2_MOD4") == 0;
    require(mod4 ? count == 4 : count == 7 && strcmp(fields[0], "C2_MOD8") == 0,
            "invalid Case-2 record");
    Digit h[C2_VERTICES][C2_VERTICES], dual[C2_PAIRS];
    read_digits(fields[mod4 ? 2 : 3], (Digit *)&h, sizeof h, 2);
    read_digits(fields[mod4 ? 3 : 6], dual, C2_PAIRS, 1);

    Edge ones[C2_EDGES], twos[C2_DOUBLE_EDGES];
    Digit m4[C2_GAUGED_ROWS][C2_EDGES] = {{0}}, rhs[C2_GAUGED_ROWS] = {0};
    c2_matrix(h, ones, twos, m4, rhs);
    if (mod4) {
        verify_dual(C2_PAIRS, C2_EDGES, m4, dual, NULL, 2);
        require(dot(dual, rhs, C2_PAIRS) % 2 == 1, "mod-4 dual RHS product is not 1");
    } else {
        int dim = read_integer(fields[2], C2_EDGES);
        Digit sol[C2_EDGES], kernel[C2_EDGES][C2_EDGES];
        append_gauge(fields[4], ones, m4);
        read_digits(fields[5], sol, C2_EDGES, 1);
        read_columns("C2_KCOL", dim, C2_EDGES, kernel, 2);
        for (int r = 0; r < C2_GAUGED_ROWS; ++r)
            require(dot(m4[r], sol, C2_EDGES) % 2 == rhs[r], "invalid gauged mod-4 solution");

        int s[C2_VERTICES][C2_VERTICES];
        for (int i = 0; i < C2_VERTICES; ++i)
            for (int j = 0; j < C2_VERTICES; ++j)
                s[i][j] = h[i][j];
        negate_column(s, ones, sol);
        int base = f8_dual(s, dual);
        require(base == 1, "mod-8 dual base product is not 1");

        /* Linearity turns the dot product against each delta into a parity comparison. */
        for (int p = 0; p < dim; ++p) {
            negate_column(s, ones, kernel[p]);
            require(f8_dual(s, dual) == base, "mod-8 dual single-column product is nonzero");
            for (int q = p + 1; q < dim; ++q) {
                negate_column(s, ones, kernel[q]);
                require(f8_dual(s, dual) == base, "mod-8 dual column-pair product is nonzero");
                negate_column(s, ones, kernel[q]);
            }
            negate_column(s, ones, kernel[p]);
        }
        for (int e = 0; e < C2_DOUBLE_EDGES; ++e) {
            negate_edge(s, twos[e]);
            require(f8_dual(s, dual) == base, "mod-8 dual 2-edge flip product is nonzero");
            negate_edge(s, twos[e]);
        }
        verify_kernel(C2_GAUGED_ROWS, C2_EDGES, m4, dim, kernel, 2);
    }
    return mod4;
}

int main(int argc, char **argv)
{
    require(argc == 2, "usage: tier_x_verifier2 <certificates.dat>");
    input = fopen(argv[1], "rb");
    require(input != NULL, "cannot open certificate file");
    require(read_record() == 3 && strcmp(fields[0], "LIFT45_EXACT_CERTS_V1") == 0,
            "invalid certificate header");
    require(read_integer(fields[1], C1_COUNT) == C1_COUNT &&
            read_integer(fields[2], C2_COUNT) == C2_COUNT, "incorrect case counts");

    Digit signatures[C1_COUNT][C1_VERTICES];
    int linear = 0, mod4 = 0;
    for (int i = 0; i < C1_COUNT; ++i)
        linear += verify_case1(signatures, i);
    for (int i = 0; i < C2_COUNT; ++i)
        mod4 += verify_case2();
    require(linear == 77 && mod4 == 1110, "incorrect certificate subtype counts");
    require(fgetc(input) == EOF && !ferror(input), "unexpected trailing data or read failure");
    require(fclose(input) == 0, "certificate close failed");

    printf("{\"verifier\":\"verifier2_c99_blind\",\"verified\":true,"
           "\"case1_verified\":%d,\"case1_unique_k4_sigs\":%d,"
           "\"case1_lin\":%d,\"case1_quad\":%d,\"case2_verified\":%d,"
           "\"case2_mod4\":%d,\"case2_mod8\":%d,\"total_verified\":%d}\n",
           C1_COUNT, C1_COUNT, linear, C1_COUNT - linear, C2_COUNT,
           mod4, C2_COUNT - mod4, C1_COUNT + C2_COUNT);
    return EXIT_SUCCESS;
}
