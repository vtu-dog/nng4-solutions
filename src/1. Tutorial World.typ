#import "common.typ": init, theorem as t
#show: doc => init(doc, 8)


== the `rfl` tactic
#t[if $x$ and $q$ are arbitrary natural numbers, then $37x + q = 37x + q$.]

New tactics:
- `rfl` $arrow$ reflexivity of equality

```lean
example (x q : ℕ) : 37 * x + q = 37 * x + q := by
  rfl  -- X = X
```


== the `rw` tactic
#t[if $x$ and $y$ are natural numbers, and $y = x + 7$, then $2y = 2(x + 7)$.]

New tactics:
- `rw` $arrow$ substitution

Notes: replace LHS $y$ with the provided identity.

```lean
example (x y : ℕ) (h : y = x + 7) : 2 * y = 2 * (x + 7) := by
  rw [h]  -- 2 * (x + 7) = 2 * (x + 7)
  rfl     -- X = X
```

== numbers
#t[$2$ is the number after the number after $0$.]

New theorems:
- `one_eq_succ_zero` $arrow$ $1 = "succ" 0$
- `two_eq_succ_one` $arrow$ $2 = "succ" 1$
- `three_eq_succ_two` $arrow$ $3 = "succ" 2$
- `four_eq_succ_three` $arrow$ $4 = "succ" 3$

Notes: sequential LHS substitution.

```lean
example : 2 = succ (succ 0) := by
  rw [two_eq_succ_one]   -- succ 1 = succ (succ 0)
  rw [one_eq_succ_zero]  -- succ (succ 0) = succ (succ 0)
  rfl                    -- X = X
```


== rewriting backwards
#t[$2$ is the number after the number after $0$.]

New tactics:
- `rw [← X]` $arrow$ backwards substitution

Notes: sequential RHS substitution.

```lean
example : 2 = succ (succ 0) := by
  rw [← one_eq_succ_zero]  -- 2 = succ 1
  rw [← two_eq_succ_one]   -- 2 = 2
  rfl                      -- X = X
```

== adding zero
#t[$a + (b + 0) + (c + 0) = a + b + c$.]

New tactics:
- `repeat rw [X]` $arrow$ keep rewriting until the specified tactic fails (revealed after solving the level)

New theorems:
- `add_zero` $arrow$ $a + 0 = a$

Notes: sequential absorption of $0$s.

```lean
example (a b c : ℕ) : a + (b + 0) + (c + 0) = a + b + c := by
  rw [add_zero]  -- a + b + (c + 0) = a + b + c
  rw [add_zero]  -- a + b + c = a + b + c
  rfl            -- X = X
```


== precision rewriting
#t[$a + (b + 0) + (c + 0) = a + b + c$.]

New tactics:
- `rw [X y]` $arrow$ substitute with explicit pattern

Notes: same as above, but with explicit patterns; I swapped the rewrite order for funsies.

```lean
example (a b c : ℕ) : a + (b + 0) + (c + 0) = a + b + c := by
  rw [add_zero c]  -- a + (b + 0) + c = a + b + c
  rw [add_zero b]  -- a + b + c = a + b + c
  rfl              -- X = X
```


== `add_succ`
#t[for all natural numbers $a$, we have $"succ"(a) = a + 1$.]

New theorems:
- `add_succ` $arrow$ $a + "succ" d = "succ" (a + d)$

Notes: unravel $1$, absorb it into the successor function, collapse $0$.

```lean
theorem succ_eq_add_one n : succ n = n + 1 := by
  rw [one_eq_succ_zero]  -- succ n = n + succ 0
  rw [add_succ]          -- succ n = succ (n + 0)
  rw [add_zero]          -- succ n = succ n
  rfl                    -- X = X
```


== $2+2=4$
#t[$2+2=4$.]

New tactics:
- `nth_rewrite n [X]` $arrow$ rewrite the $n$th pattern occurrence

Notes: absorb one of the $2$s into the other, then collapse.

```lean
example : (2 : ℕ) + 2 = 4 := by
  nth_rewrite 2 [two_eq_succ_one]  -- 2 + succ 1 = 4
  rw [add_succ]                    -- succ (2 + 1) = 4
  rw [← succ_eq_add_one]           -- succ (succ 2) = 4
  rw [← three_eq_succ_two]         -- succ 3 = 4
  rw [← four_eq_succ_three]        -- 4 = 4
  rfl                              -- X = X
```
