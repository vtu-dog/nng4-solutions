#import "common.typ": init, theorem as t
#show: doc => init(doc, 11)


== the `exact` tactic
#t[assuming $x + y = 37$ and $3 x + z = 42$, we have $x + y = 37$.]

New tactics:
- `exact` $arrow$ closes a goal which is exactly one of the hypotheses

Notes: not sure why `h2` is included.

```lean
example (x y z : ℕ) (h1 : x + y = 37) (h2 : 3 * x + z = 42) :
  x + y = 37
:= by
  exact h1  -- h1 = goal
```


== `exact` practice
#t[assuming $0 + x = (0 + y) + 2$, we have $x = y + 2$.]

New tactics:
- `rw _ at h` $arrow$ rewrites at `h` instead of at the goal

Notes: isn't there a way to switch to `h` until stated otherwise?

```lean
example (x : ℕ) (h : 0 + x = 0 + y + 2) : x = y + 2 := by
  repeat rw [zero_add] at h  -- h: x = y + 2
  exact h                    -- h = goal
```


== the `apply` tactic
#t[if $x = 37$ and we know that $x = 37 arrow.double y=42$ then we can deduce $y = 42$.]

New tactics:
- `apply p_impl_q at p` $arrow$ implication substitution

Notes: we can also argue backwards.

```lean
example (x y : ℕ) (h1 : x = 37) (h2 : x = 37 → y = 42) : y = 42 := by
  apply h2 at h1  -- h1: y = 42
  exact h1        -- h1 = goal
```


== `succ_inj`: the successor function is injective
#t[if $x + 1 = 4$ then $x = 3$.]

New theorems:
- `succ_inj` $arrow$ successor function is injective (Peano)

Notes: `succ_inj` is a function, which accepts $a$, $b$, a hypothesis $h: "succ" a = "succ" b$, and outputs a proof $a = b$ -- neat!

```lean
example (x : ℕ) (h : x + 1 = 4) : x = 3 := by
  rw [four_eq_succ_three] at h  -- h: x + 1 = succ 3
  rw [← succ_eq_add_one] at h   -- h: succ x = succ 3
  apply succ_inj at h           -- h: x = 3
  exact h                       -- h = goal
```


== arguing backwards
#t[if $x + 1 = 4$ then $x = 3$.]

Notes: exactly what I had in mind in the `apply` section.

```lean
example (x : ℕ) (h : x + 1 = 4) : x = 3 := by
  apply succ_inj             -- succ x = succ 3
  rw [succ_eq_add_one]       -- x + 1 = succ 3
  rw [← four_eq_succ_three]  -- x + 1 = 4
  exact h                    -- X = X
```


== `intro`
#t[$x = 37 arrow.double x = 37$.]

New tactics:
- `intro p_impl_q` $arrow$ assume $p$ and set $q$ as a goal

Notes: natural deduction is rearing its head again.

```lean
example (x : ℕ) : x = 37 → x = 37 := by
  intro h  -- h: x = 37; goal: x = 37
  exact h  -- h = goal
```


== `intro` practice
#t[$x + 1 = y + 1 arrow.double x = y$.]

Notes: can be done backwards by using `intro` as the first tactic.

```lean
example (x : ℕ) : x + 1 = y + 1 → x = y := by
  repeat rw [← succ_eq_add_one]  -- succ x = succ y → x = y
  intro h                        -- h: succ x = succ y; goal: x = y
  apply succ_inj at h            -- h: x = y
  exact h                        -- h = goal
```


== $eq.not$
#t[if $x = y$ and $x eq.not y$ then we can deduce a contradiction.]

New definitions:
- $a eq.not b$ $arrow$ notation for $(a = b) arrow.double "False"$

Notes: alternatively, we can `apply h2 at h1`.

```lean
example (x y : ℕ) (h1 : x = y) (h2 : x ≠ y) : False := by
  apply h2  -- goal: x = y
  exact h1  -- h1 = goal
```


== `zero_ne_succ`
#t[$0 eq.not 1$.]

New theorems:
- `zero_ne_succ` $arrow$ no $"Nat"$ has a successor of $0$ (Peano)

Notes: trivial, just remember to treat $eq.not$ as an implication.

```lean
theorem zero_ne_one : (0 : ℕ) ≠ 1 := by
  intro h                     -- h: 0 = 1
  rw [one_eq_succ_zero] at h  -- h: 0 = succ 0
  apply zero_ne_succ at h     -- h: False
  exact h                     -- h = goal
```


== $1 eq.not 0$
#t[$1 eq.not 0$.]

New tactics:
- `symm` $arrow$ change $X = Y$ to $Y = X$

Notes: can also use `exact` instead of `apply`.

```lean
theorem one_ne_zero : (1 : ℕ) ≠ 0 := by
  symm               -- 0 ≠ 1
  apply zero_ne_one  -- exact proof
```


== $2 + 2 eq.not 5$
#t[$2 + 2 eq.not 5$.]

Notes: thankfully, the numbers were already unrolled.

```lean
example :
  succ (succ 0) + succ (succ 0) ≠ succ (succ (succ (succ (succ 0))))
:= by
  intro h                     -- h: succ (succ 0) + succ (succ 0) = RHS
  repeat rw [add_succ] at h   -- h: succ (succ (succ (succ 0) + 0)) = RHS
  rw [add_zero] at h          -- h: succ (succ (succ (succ 0))) = RHS
  repeat apply succ_inj at h  -- h: 0 = succ 0
  apply zero_ne_succ at h     -- h: False
  exact h                     -- h = goal
```
