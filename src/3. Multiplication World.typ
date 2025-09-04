#import "common.typ": init, theorem as t
#show: doc => init(doc, 9)


== `mul_one`
#t[for any natural number $m$, we have $m times 1 = m$.]

New theorems:
- `mul_zero` $arrow$ $a times 0 = 0$
- `mul_succ` $arrow$ $a times "succ" b = a times b + a$

```lean
theorem mul_one (m : ℕ) : m * 1 = m := by
  rw [one_eq_succ_zero]  -- m * succ 0 = m
  rw [mul_succ]          -- m * 0 + m = m
  rw [mul_zero]          -- 0 + m = m
  rw [zero_add]          -- m = m
  rfl                    -- X = X
```


== `zero_mul`
#t[for all natural numbers $m$, we have $0 times m = 0$.]

Notes: surprisingly tricky! I don't think it can be done without induction.

```lean
theorem zero_mul (m : ℕ) : 0 * m = 0 := by
  induction m with d hd  -- [base] 0 * 0 = 0
  rw [mul_zero]          -- 0 = 0
  rfl                    -- X = X
                         -- [thus] hd: 0 * d = 0
                         -- [goal] 0 * succ d = 0
  rw [mul_succ]          -- 0 * d + 0 = 0
  rw [hd]                -- 0 + 0 = 0
  rw [add_zero]          -- 0 = 0
  rfl                    -- X = X
```


== `succ_mul`
#t[for all natural numbers $a$ and $b$, we have $("succ" a) times b = a times b + b$.]

Notes: lots of busywork at the very end, unless you remember to use `add_right_comm` (which I didn't at first -- `succ_eq_add_one` was the culprit). Other than that, the proof is fairly mechanical.

```lean
theorem succ_mul (a b : ℕ) : succ a * b = a * b + b := by
  induction b with d hd  -- [base] succ a * 0 = a * 0 + 0
  rw [mul_zero]          -- 0 = a * 0 + 0
  rw [mul_zero]          -- 0 = 0 + 0
  rw [add_zero]          -- 0 = 0
  rfl                    -- X = X
                         -- [thus] hd: succ a * d = a * d + d
                         -- [goal] succ a * succ d = a * succ d + succ d
  rw [mul_succ]          -- succ a * d + succ a = a * succ d + succ d
  rw [mul_succ]          -- succ a * d + succ a = a * d + a + succ d
  rw [hd]                -- a * d + d + succ a = a * d + a + succ d
  rw [add_succ]          -- succ (a * d + d + a) = a * d + a + succ d
  rw [add_succ]          -- succ (a * d + d + a) = succ (a * d + a + d)
  rw [add_right_comm]    -- succ (a * d + a + d) = succ (a * d + a + d)
  rfl                    -- X = X
```


== `mul_comm`
#t[multiplication is commutative.]

Notes: trivial compared to the previous level.

```lean
theorem mul_comm (a b : ℕ) : a * b = b * a := by
  induction b with d hd    -- [base] a * 0 = 0 * a
  rw [mul_zero, zero_mul]  -- 0 = 0
  rfl                      -- X = X
                           -- [thus] hd: a * d = d * a
                           -- [goal] a * succ d = succ d * a
  rw [mul_succ, succ_mul]  -- a * d + a = d * a + a
  rw [hd]                  -- d * a + a = d * a + a
  rfl                      -- X = X
```


== `one_mul`
#t[for any natural number $m$, we have $1 times m = m$.]

Notes: just a mirror version of `mul_one`, and since we proved commutativity...

```lean
theorem one_mul (m : ℕ): 1 * m = m := by
  rw [mul_comm]  -- m * 1 = m
  rw [mul_one]   -- m = m
  rfl            -- X = X
```


== `two_mul`
#t[for any natural number $m$, we have $2 times m = m + m$.]

```lean
theorem two_mul (m : ℕ): 2 * m = m + m := by
  rw [two_eq_succ_one]  -- succ 1 * m = m + m
  rw [succ_mul]         -- 1 * m + m = m + m
  rw [one_mul]          -- m + m = m + m
  rfl                   -- X = X
```


== `mul_add`
#t[multiplication is distributive over addition on the left. In other words, for all natural numbers $a, b$ and $c$, we have $a(b + c) = a b + a c$.]

Notes: somewhat surprisingly, induction over $c$ is more succinct (5 rewrites).

```lean
theorem mul_add (a b c : ℕ) : a * (b + c) = a * b + a * c := by
  induction a with d hd    -- [base] 0 * (b + c) = 0 * b + 0 * c
  repeat rw [zero_mul]     -- 0 = 0 + 0
  rw [add_zero]            -- 0 = 0
  rfl                      -- X = X
                           -- [thus] hd: d * (b + c) = d * b + d * c
                           -- [goal] succ d * (b + c) = succ d * b + succ d * c
  rw [succ_mul]            -- d * (b + c) + (b + c) = succ d * b + succ d * c
  rw [hd]                  -- d * b + d * c + (b + c) = succ d * b + succ d * c
  rw [succ_mul]            -- d * b + d * c + (b + c) = d * b + b + succ d * c
  rw [add_right_comm]      -- d * b + (b + c) + d * c = d * b + b + succ d * c
  rw [succ_mul]            -- d * b + (b + c) + d * c = d * b + b + (d * c + c)
  rw [← add_assoc]         -- d * b + b + c + d * c = d * b + b + (d * c + c)
  rw [add_comm (_ * _) c]  -- d * b + b + c + d * c = d * b + b + (c + d * c)
  rw [← add_assoc]         -- d * b + b + c + d * c = d * b + b + c + d * c
  rfl                      -- X = X
```


== `add_mul`
#t[addition is distributive over multiplication. In other words, for all natural numbers $a, b$ and $c$, we have $(a + b) times c = a c + b c$.]

Notes: mirror version of `mul_add`, so fiddling with commutativity is sufficient.

```lean
theorem add_mul (a b c : ℕ) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add]  -- c * a + c * b = a * c + b * c
  repeat rw [mul_comm c]  -- a * c + c * b = a * c + b * c
  rfl                     -- X = X
```


== `mul_assoc`
#t[multiplication is associative. In other words, for all natural numbers $a, b$ and $c$, we have $(a b)c=a(b c)$.]

Notes: easier than expected, the terms aligned perfectly.

```lean
theorem mul_assoc (a b c : ℕ) : (a * b) * c = a * (b * c) := by
  induction c with d hd  -- [base] a * b * 0 = a * (b * 0)
  repeat rw [mul_zero]   -- 0 = 0
  rfl                    -- X = X
                         -- [thus] hd: a * b * d = a * (b * d)
                         -- [goal] a * b * succ d = a * (b * succ d)
  repeat rw [mul_succ]   -- a * b * d + a * b = a * (b * d + b)
  rw [mul_add]           -- a * b * d + a * b = a * (b * d) + a * b
  rw [hd]                -- a * (b * d) + a * b = a * (b * d) + a * b
  rfl                    -- X = X
```
