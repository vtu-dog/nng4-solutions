#import "common.typ": init, theorem as t
#show: doc => init(doc, 5)


== `zero_add`
#t[for all natural numbers $n$, we have $0 + n = n$.]

New tactics:
- `induction n with d hd` $arrow$ induction on `n`, with the inductive variable in the successor case being `d`, and the inductive hypothesis being `hd` (available once the base case is proven)

Notes: since we don't know whether $n$ is $0$ or a successor, we can use induction to split into these two cases.

```lean
theorem zero_add (n : ℕ) : 0 + n = n := by
  induction n with d hd  -- [base] 0 + 0 = 0
  rw [add_zero]          -- 0 = 0
  rfl                    -- X = X
                         -- [thus] hd: 0 + d = d
                         -- [goal] 0 + succ d = succ d
  rw [add_succ]          -- succ (0 + d) = succ d
  rw [hd]                -- succ d = succ d
  rfl                    -- X = X
```


== `succ_add`
#t[for all natural numbers $a, b$, we have $"succ"(a) + b = "succ"(a + b)$.]

Notes: induction over $b$.

```lean
theorem succ_add (a b : ℕ) : succ a + b = succ (a + b) := by
  induction b with d hd  -- [base] succ a + 0 = succ (a + 0)
  repeat rw [add_zero]   -- succ a = succ a
  rfl                    -- X = X
                         -- [thus] hd: succ a + d = succ (a + d)
                         -- [goal] succ a + succ d = succ (a + succ d)
  rw [add_succ]          -- succ (succ a + d) = succ (a + succ d)
  rw [hd]                -- succ (succ (a + d)) = succ (a + succ d)
  rw [← add_succ]        -- succ (a + succ d) = succ (a + succ d)
  rfl                    -- X = X
```


== `add_comm` (level boss)
#t[on the set of natural numbers, addition is commutative. In other words, if $a$ and $b$ are arbitrary natural numbers, then $a + b = b + a$.]

Notes: induction over $a$, though the choice is arbitrary.

```lean
theorem add_comm (a b : ℕ) : a + b = b + a := by
  induction a with d hd        -- [base] 0 + b = b + 0
  rw [zero_add, add_zero]      -- b = b
  rfl                          -- X = X
                               -- [thus] hd: d + b = b + d
                               -- [goal] succ d + b = b + succ d
  rw [succ_add]                -- succ (d + b) = b + succ d
  rw [add_succ]                -- succ (d + b) = succ (b + d)
  rw [hd]                      -- succ (b + d) = succ (b + d)
  rfl                          -- X = X
```


== `add_assoc` (associativity of addition)
#t[on the set of natural numbers, addition is associative. In other words, if $a, b$ and $c$ are arbitrary natural numbers, we have $(a + b) + c = a + (b + c)$.]

Notes: induction over $c$ (note that $b$ also works). I opted to use `repeat` quite liberally, as I feel the in-between steps are easy enough to follow.

```lean
theorem add_assoc (a b c : ℕ) : a + b + c = a + (b + c) := by
  induction c with d hd  -- [base] a + b + 0 = a + (b + 0)
  repeat rw [add_zero]   -- a + b = a + b
  rfl                    -- X = X
                         -- [thus] hd: a + b + d = a + (b + d)
                         -- [goal] a + b + succ d = a + (b + succ d)
  repeat rw [add_succ]   -- succ (a + b + d) = succ (a + (b + d))
  rw [← hd]              -- succ (a + b + d) = succ (a + b + d)
  rfl                    -- X = X
```


== `add_right_comm`
#t[if $a, b$ and $c$ are arbitrary natural numbers, we have $(a + b) + c = (a + c) + b$.]

Notes: no induction this time, just move the brackets and variables around.

```lean
theorem add_right_comm (a b c : ℕ) : a + b + c = a + c + b := by
  rw [add_comm a c]  -- a + b + c = c + a + b
  rw [add_assoc c]   -- a + b + c = c + (a + b)
  rw [add_comm c]    -- a + b + c = a + b + c
  rfl                -- X = X
```
