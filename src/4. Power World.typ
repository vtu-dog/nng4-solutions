#import "common.typ": init, theorem as t
#show: doc => init(doc, 10)


== `zero_pow_zero`
#t[$0^0 = 0$.]

New theorems:
- `pow_zero` $arrow$ $a^0 = 1$

```lean
theorem zero_pow_zero : (0 : ℕ) ^ 0 = 1 := by
  rw [pow_zero]  -- 1 = 1
  rfl            -- X = X
```


== `zero_pow_succ`
#t[for all numbers $m$, $0^"succ"(m) = 0$.]

New theorems:
- `pow_succ` $arrow$ $a^"succ"(b) = a^b times a$

```lean
theorem zero_pow_succ (m : ℕ) : (0 : ℕ) ^ (succ m) = 0 := by
  rw [pow_succ]  -- 0 ^ m * 0 = 0
  rw [mul_zero]  -- 0 = 0
  rfl            -- X = X
```

== `pow_one`
#t[for all naturals $a$, $a^1 = a$.]

Notes: trivial.

```lean
theorem pow_one (a : ℕ) : a ^ 1 = a := by
  rw [one_eq_succ_zero]   -- a ^ succ 0 = a
  rw [pow_succ]           -- a ^ 0 * a = a
  rw [pow_zero, one_mul]  -- a = A
  rfl                     -- X = X
```


== `one_pow`
#t[for all naturals $m$, $1^m = 1$.]

Notes: trivial; sadly, induction is unavoidable.

```lean
theorem one_pow (m : ℕ) : (1 : ℕ) ^ m = 1 := by
  induction m with d hd  -- [base] 1 ^ 0 = 1
  rw [pow_zero]          -- 1 = 1
  rfl                    -- X = X
                         -- [thus] hd: 1 ^ d = 1
                         -- [goal] 1 ^ succ d = 1
  rw [pow_succ]          -- 1 ^ d * 1 = 1
  rw [hd]                -- 1 * 1 = 1
  rw [mul_one]           -- 1 = 1
  rfl                    -- X = X
```


== `pow_two`
#t[for all naturals $a$, $a^2 = a times a$.]

```lean
theorem pow_two (a : ℕ) : a ^ 2 = a * a := by
  rw [two_eq_succ_one]  -- a ^ succ 1 = a * a
  rw [pow_succ]         -- a ^ 1 * a = a * a
  rw [pow_one]          -- a * a = a * a
  rfl                   -- X = X
```


== `pow_add`
#t[for all naturals $a$, $m$, $n$, we have $a^(m + n) = a^m a^n$.]

Notes: choosing $n$ for induction seemed natural.

```lean
theorem pow_add (a m n : ℕ) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with d hd   -- [base] a ^ (m + 0) = a ^ m * a ^ 0
  rw [add_zero]           -- a ^ m = a ^ m * a ^ 0
  rw [pow_zero, mul_one]  -- a ^ m = a ^ m
  rfl                     -- X = X
                          -- [thus] hd: a ^ (m + d) = a ^ m * a ^ d
                          -- [goal] a ^ (m + succ d) = a ^ m * a ^ succ d
  rw [add_succ]           -- a ^ succ (m + d) = a ^ m * a ^ succ d
  repeat rw [pow_succ]    -- a ^ (m + d) * a = a ^ m * (a ^ d * a)
  rw [hd, mul_assoc]      -- a ^ m * (a ^ d * a) = a ^ m * (a ^ d * a)
  rfl                     -- X = X
```


== `mul_pow`
#t[for all naturals $a$, $b$, $n$, we have $(a b)^n = a^n b^n$.]

Notes: easy, but with the usual multiplication shenaningans.

```lean
theorem mul_pow (a b n : ℕ) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with d hd     -- [base] (a * b) ^ 0 = a ^ 0 * b ^ 0
  repeat rw [pow_zero]      -- 1 = 1 * 1
  rw [mul_one]              -- 1 = 1
  rfl                       -- X = X
                            -- [thus] hd: (a * b) ^ d = a ^ d * b ^ d
                            -- [goal] (a * b) ^ succ d = a ^ succ d * b ^ succ d
  repeat rw [pow_succ]      -- (a * b) ^ d * (a * b) = a ^ d * a * (b ^ d * b)
  rw [hd]                   -- a ^ d * b ^ d * (a * b) = a ^ d * a * (b ^ d * b)
  rw [mul_comm]             -- a * b * (a ^ d * b ^ d) = a ^ d * a * (b ^ d * b)
  nth_rewrite 5 [mul_comm]  -- a * b * (a ^ d * b ^ d) = a * a ^ d * (b ^ d * b)
  repeat rw [← mul_assoc]   -- a * b * a ^ d * b ^ d = a * a ^ d * b ^ d * b
  nth_rewrite 4 [mul_comm]  -- a * b * a ^ d * b ^ d = b * (a * a ^ d * b ^ d)
  repeat rw [← mul_assoc]   -- a * b * a ^ d * b ^ d = b * a * a ^ d * b ^ d
  nth_rewrite 6 [mul_comm]  -- a * b * a ^ d * b ^ d = a * b * a ^ d * b ^ d
  rfl                       -- X = X
```


== `pow_pow`
#t[for all naturals $a$, $m$, $n$, we have $(a^m)^n = a^(m n)$.]

Notes: tried to challenge myself and use $m$, but it seemed nasty.

```lean
theorem pow_pow (a m n : ℕ) : (a ^ m) ^ n = a ^ (m * n) := by
  induction n with d hd  -- [base] (a ^ m) ^ 0 = a ^ (m * 0)
  rw [mul_zero]          -- (a ^ m) ^ 0 = a ^ 0
  repeat rw [pow_zero]   -- 1 = 1
  rfl                    -- X = X
                         -- [thus] hd: (a ^ m) ^ d = a ^ (m * d)
                         -- [goal] (a ^ m) ^ succ d = a ^ (m * succ d)
  rw [pow_succ]          -- (a ^ m) ^ d * a ^ m = a ^ (m * succ d)
  rw [hd]                -- a ^ (m * d) * a ^ m = a ^ (m * succ d)
  rw [mul_succ]          -- a ^ (m * d) * a ^ m = a ^ (m * d + m)
  rw [pow_add]           -- a ^ (m * d) * a ^ m = a ^ (m * d) * a ^ m
  rfl                    -- X = X
```


== `add_sq`
#t[for all numbers $a$ and $b$, we have $(a + b)^2 = a^2 + b^2 + 2 a b$.]

Notes: I used `LHS` and `RHS` to signify "same LHS (RHS) as above".

```lean
theorem                  -- multiline, so the text doesn't break
  add_sq (a b : ℕ) : (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b
:= by
  rw [pow_two]           -- (a + b) * (a + b) = a ^ 2 + b ^ 2 + 2 * a * b
  rw [add_mul]           -- a * (a + b) + b * (a + b) = RHS
  repeat rw [mul_add]    -- a * a + a * b + (b * a + b * b) = RHS
  rw [← add_assoc]       -- a * a + a * b + b * a + b * b = RHS
  repeat rw [← pow_two]  -- a ^ 2 + a * b + b * a + b ^ 2 = RHS
  rw [mul_comm b a]      -- a ^ 2 + a * b + a * b + b ^ 2 = RHS
  nth_rewrite 2          -- multiline
    [add_assoc]          -- a ^ 2 + (a * b + a * b) + b ^ 2 = RHS
  nth_rewrite 5          -- multiline
    [two_eq_succ_one]    -- LHS = a ^ 2 + b ^ 2 + succ 1 * a * b
  rw [succ_mul]          -- LHS = a ^ 2 + b ^ 2 + (1 * a + a) * b
  rw [one_mul]           -- LHS = a ^ 2 + b ^ 2 + (a + a) * b
  rw [add_mul]           -- LHS = a ^ 2 + b ^ 2 + (a * b + a * b)
  rw [add_right_comm]    -- a ^ 2 + b ^ 2 + (a * b + a * b) = RHS
  rfl                    -- X = X
```


== Fermat's Last Theorem
#t[for all naturals $a$ $b$ $c$ and $n$, we have $(a+1)^(n+3) + (b+1)^(n+3) eq.not (c+1)^(n+3)$.]

Notes: trivial, duh.

```lean
theorem (a b c n : ℕ) :
  (a + 1) ^ (n + 3) + (b + 1) ^ (n + 3) ≠ (c + 1) ^ (n + 3)
:= by
  sorry  -- good luck, Kevin Buzzard & others!
```
