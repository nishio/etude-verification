// 1 つだけはみ出して読む。普通に動かすとクラッシュしない
#include <stdio.h>
#include <stdlib.h>
int main(int argc, char **argv) {
    int n = 8;
    int *a = malloc(n * sizeof(int));
    for (int i = 0; i < n; i++) a[i] = i;
    int sum = 0;
    for (int i = 0; i <= n; i++) sum += a[i];   // i == n ではみ出す
    printf("sum = %d\n", sum);
    int big = 2147483647;
    printf("big + argc = %d\n", big + argc);     // 符号付き整数の溢れ（未定義動作）
    free(a);
    return 0;
}
