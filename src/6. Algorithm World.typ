#import "common.typ": init, theorem as t
#show: doc => init(doc, 9)


== `add_left_comm`
#t[if $a$, $b$, $c$ are numbers, then $a + (b + c) = b + (a + c)$.]

```lean
theorem add_left_comm (a b c : ℕ) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc b]  -- a + (b + c) = b + a + c
  rw [add_comm b a]   -- a + (b + c) = a + b + c
  rw [add_assoc]      -- a + (b + c) = a + (b + c)
  rfl                 -- X = X
```


== making life easier
#t[if $a$, $b$, $c$ and $d$ are numbers, we have $(a + b) + (c + d) = ((a + c) + d) + b$.]

```lean
example (a b c d : ℕ) : a + b + (c + d) = a + c + d + b := by
  repeat rw [add_assoc]   -- a + (b + (c + d)) = a + (c + (d + b))
  rw [add_left_comm b c]  -- a + (c + (b + d)) = a + (c + (d + b))
  rw [add_comm b d]       -- a + (c + (d + b)) = a + (c + (d + b))
  rfl                     -- X = X
```


== making life simple
#t[if $a, b, ...h$ are arbitrary natural numbers, we have $(d+f)+(h+(a+c))+(g+e+b)=a+b+c+d+e+f+g+h$.]

New tactics:
- `simp` $arrow$ simplify lemmas tagged with `simp`
- `simp only [lemma_n]` $arrow$ simplify using only the provided lemmas

```lean
example (a b c d e f g h : ℕ) :
  (d + f) + (h + (a + c)) + (g + e + b) = a + b + c + d + e + f + g + h
:= by
  simp only [add_assoc, add_left_comm, add_comm]
```


== the simplest approach
#t[same as above.]

New tactics:
- `simp_add` $arrow$ equivalent to `simp only [add_assoc, add_left_comm, add_comm]`

```lean
example (a b c d e f g h : ℕ) :
  (d + f) + (h + (a + c)) + (g + e + b) = a + b + c + d + e + f + g + h
:= by
  simp_add
```


== pred
#t[if $"succ"(a) = "succ"(b)$ then $a = b$.]

New theorems:
- `pred_succ` $arrow$ `pred (succ n) = n`

```lean
example (a b : ℕ) (h : succ a = succ b) : a = b := by
  rw [← pred_succ a]  -- pred (succ a) = b
  rw [← pred_succ b]  -- pred (succ a) = pred (succ b)
  rw [← h]            -- pred (succ a) = pred (succ a)
  rfl                 -- X = X
```


== is_zero
#t[$"succ"(a) eq.not 0$.]

New tactics:
- `trivial` $arrow$ solve the goal `True`

New theorems:
- `is_zero_succ` $arrow$ `is_zero (succ a) = False`
- `is_zero_zero` $arrow$ `is_zero 0 = True`

```lean
theorem succ_ne_zero (a : ℕ) : succ a ≠ 0 := by
  intro h                -- h: succ a = 0
  rw [← is_zero_succ a]  -- goal: is_zero (succ a)
  rw [h]                 -- goal: is_zero 0
  rw [is_zero_zero]      -- goal: True
  trivial                -- done
```


== an algorithm for equality
#t[if $a eq.not b$ then $"succ"(a) eq.not "succ"(b)$.]

New tactics:
- `contrapose!` $arrow$ replace setup with its contrapositive

```lean
theorem succ_ne_succ (m n : ℕ) (h : m ≠ n) : succ m ≠ succ n := by
  contrapose! h        -- h: succ m = succ n
  apply succ_inj at h  -- h: m = n
  trivial              -- h = goal
```


== decide
#t[$20 + 20 = 40$.]

New tactics:
- `decide` $arrow$ solve a goal using available algorithms

```lean
example : (20 : ℕ) + 20 = 40 := by
  decide
```


== decide again
#t[$2 + 2 eq.not 5$.]

```lean
example : (2 : ℕ) + 2 ≠ 5 := by
  decide
```
