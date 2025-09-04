#import "common.typ": init, theorem as t
#show: doc => init(doc, 11)


== the `use` tactic
#t[if $x$ is a number, then $x lt.eq x$.]

New theorems:
- `a ≤ b` $arrow$ notation for $exists. c, b = a + c$

New tactics:
- `use` $arrow$ make progress with $exists$-type goals

```lean
theorem le_refl (x : ℕ) : x ≤ x := by
  use 0          -- x = x + 0
  rw [add_zero]  -- x = x
  rfl            -- X = X
```


== $0 lt.eq x$
#t[if $x$ is a number, then $0 lt.eq x$.]

Notes: the trick was to use a variable, huh.

```lean
theorem zero_le (x : ℕ) : 0 ≤ x := by
  use x          -- x = 0 + x
  rw [zero_add]  -- x = x
  rfl            -- X = X
```


== $x lt.eq "succ" x$
#t[if $x$ is a number, then $x lt.eq "succ"(x)$.]

```lean
theorem le_succ_self (x : ℕ) : x ≤ succ x := by
  use 1                    -- succ x = x + 1
  exact succ_eq_add_one x  -- done
```


== $x lt.eq y$ and $y lt.eq z$ implies $x lt.eq z$
#t[if $x lt.eq y$ and $y lt.eq z$, then $x lt.eq z$.]

```lean
theorem le_trans (x y z : ℕ) (hxy : x ≤ y) (hyz : y ≤ z) :
  x ≤ z
:= by
  cases hxy with a ha  -- ha: y = x + a
  cases hyz with b hb  -- hb: z = y + b
  use a + b            -- z = x + (a + b)
  rw [← add_assoc]     -- z = x + a + b
  rw [ha] at hb        -- hb: z = x + a + b
  exact hb             -- hb = goal
```


== $x lt.eq 0 => x = 0$
#t[if $x lt.eq 0$, then $x = 0$.]

```lean
theorem le_zero (x : ℕ) (hx : x ≤ 0) : x = 0 := by
  cases hx with a               -- h: 0 = x + a
  symm at h                     -- h: x + a = 0
  apply add_right_eq_zero at h  -- h: x = 0
  exact h                       -- h = goal
```


== $x lt.eq y$ and $y lt.eq x$ implies $x = y$
#t[if $x lt.eq y$ and $y lt.eq x$, then $x = y$.]

Notes: somewhat confusing with all these variables.

```lean
theorem le_antisymm (x y : ℕ) (hxy : x ≤ y) (hyx : y ≤ x) :
  x = y
:= by
  cases hxy with a ha            -- ha: y = x + a
  cases hyx with b hb            -- hb: x = y + b
  rw [hb] at ha                  -- ha: y = y + b + a
  symm at ha                     -- ha: y + b + a = y
  rw [add_assoc] at ha           -- ha: y + (b + a) = y
  apply add_right_eq_self at ha  -- ha: b + a = 0
  apply add_right_eq_zero at ha  -- ha: b = 0
  rw [ha, add_zero] at hb        -- hb: x = y
  exact hb                       -- hb = goal
```


== dealing with `or`
#t[if $x = 37$ or $y = 42$, then $y = 42$ or $x = 37$.]

New tactics:
- `left` (`right`) $arrow$ change $P or Q$ to $P$ ($Q$)

```lean
example (x y : ℕ) (h : x = 37 ∨ y = 42) : y = 42 ∨ x = 37 := by
  cases h with hx hy  -- hx: x = 37
  right               -- goal: x = 37
  exact hx            -- hx = goal; hy: y = 42
  left                -- goal: y = 42
  exact hy            -- hy = goal
```


== $x lt.eq y or y lt.eq x$
#t[if $x$ and $y$ are numbers, then either $x lt.eq y$ or $y lt.eq x$.]

Notes: the most complicated proof yet, even with inline hints; I admit to having looked up the solution online halfway through.

```lean
theorem le_total (x y : ℕ) : x ≤ y ∨ y ≤ x := by
  induction y with d hd    -- [base] x ≤ 0 ∨ 0 ≤ x
  right                    -- 0 ≤ x
  exact zero_le x          -- done
                           -- [thus] hd: x ≤ d ∨ d ≤ x
                           -- [goal] x ≤ succ d ∨ succ d ≤ x
  cases hd with xled dlex  -- xled: x ≤ d
  left                     -- x ≤ succ d
  exact le_trans           -- xled -> goal
      x d (succ d) xled (le_succ_self d)
                           -- dlex: d ≤ x
  cases dlex with a ha     -- ha: x = d + a
  cases a with b           -- ha: x = d + 0
  rw [add_zero] at ha      -- ha: x = d
  rw [ha]                  -- d ≤ succ d ∨ succ d ≤ d
  left                     -- d ≤ succ d
  exact le_succ_self d     -- dlex -> goal
                           -- ha: x = d + succ b
  rw [add_succ] at ha      -- ha: x = succ (d + b)
  rw [← succ_add] at ha    -- ha: x = succ d + b
  right                    -- succ d ≤ x
  use b                    -- x = succ d + b
  exact ha                 -- ha = goal
```


== $"succ" x lt.eq "succ" y arrow x lt.eq y$
#t[if $"succ"(x) lt.eq "succ"(y)$ then $x lt.eq y$.]

```lean
theorem succ_le_succ (x y : ℕ) (hx : succ x ≤ succ y) : x ≤ y := by
  cases hx with d hd           -- hd: succ y = succ x + d
  use d                        -- y = x + d
  rw [succ_add] at hd          -- hd: succ y = succ (x + d)
  exact succ_inj y (x + d) hd  -- done
```


== $x lt.eq 1$
#t[if $x lt.eq 1$ then either $x = 0$ or $x = 1$.]


```lean
theorem le_one (x : ℕ) (hx : x ≤ 1) : x = 0 ∨ x = 1 := by
  cases x                      -- hx: 0 ≤ 1
                               -- goal: 0 = 0 ∨ 0 = 1
  left                         -- 0 = 0
  rfl                          -- X = X
  rw [one_eq_succ_zero] at hx  -- hx: succ a ≤ succ 0
                               -- goal: succ a = 0 ∨ succ a = 1
  apply succ_le_succ at hx     -- hx: a ≤ 0
  apply le_zero at hx          -- hx: a = 0
  right                        -- succ a = 1
  rw [one_eq_succ_zero, hx]    -- succ 0 = succ 0
  rfl                          -- X = X
```


== `le_two`
#t[if $x lt.eq 2$ then either $x = 0$ or $1$ or $2$.]

Notes: not at all complicated, just a bit long.

```lean
theorem le_two (x : ℕ) (hx : x ≤ 2) : x = 0 ∨ x = 1 ∨ x = 2 := by
  cases x                      -- hx: 0 ≤ 2
                               -- goal: 0 = 0 ∨ 0 = 1 ∨ 0 = 2
  left                         -- 0 = 0
  rfl                          -- X = X
                               -- hx: succ a ≤ 2
                               -- goal: succ a = 0 ∨ succ a = 1 ∨ succ a = 2
  cases a with x               -- hx: succ 0 ≤ 2
                               -- goal: succ 0 = 0 ∨ succ 0 = 1 ∨ succ 0 = 2
  right                        -- succ 0 = 1 ∨ succ 0 = 2
  left                         -- succ 0 = 1
  decide                       -- done
                               -- hx: succ (succ x) ≤ 2
                               -- goal: succ (succ x) = 0
                               --     ∨ succ (succ x) = 1
                               --     ∨ succ (succ x) = 2
  right                        -- succ (succ x) = 1 ∨ succ (succ x) = 2
  right                        -- succ (succ x) = 2
  rw [two_eq_succ_one] at hx   -- hx: succ (succ x) ≤ succ 1
  apply succ_le_succ at hx     -- hx: succ x ≤ 1
  rw [one_eq_succ_zero] at hx  -- hx: succ x ≤ succ 0
  apply succ_le_succ at hx     -- hx: x ≤ 0
  apply le_zero at hx          -- hx: x = 0
  rw [hx]                      -- succ (succ 0) = 2
  decide                       -- done
```
