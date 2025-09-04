#import "common.typ": init
#show: doc => init(doc, 10)


== `mul_le_mul_right`

New theorems:
- `mul_*` $arrow$ most of the basic multiplication laws

```lean
theorem mul_le_mul_right (a b t : ℕ) (h : a ≤ b) :
  a * t ≤ b * t
:= by
  cases h with d hd  -- hd: b = a + d
  use (d * t)        -- b * t = a * t + d * t
  rw [hd]            -- (a + d) * t = a * t + d * t
  rw [← add_mul]     -- (a + d) * t = (a + d) * t
  rfl                -- X = X
```


== `mul_left_ne_zero`

Notes: would be quite annoying to deal with if not for `contrapose!`.

```lean
theorem mul_left_ne_zero (a b : ℕ) (h : a * b ≠ 0) : b ≠ 0 := by
  contrapose! h     -- h: b = 0; goal: a * b = 0
  rw [h]            -- a * 0 = 0
  exact mul_zero a  -- done
```


== `eq_succ_of_ne_zero`

New tactics:
- `tauto` $arrow$ solve a goal using truth tables

```lean
theorem eq_succ_of_ne_zero (a : ℕ) (ha : a ≠ 0) :
  ∃ n, a = succ n
:= by
  cases a with d  -- ha: 0 ≠ 0; goal: ∃ n, 0 = succ n
  tauto           -- False -> True -> done
                  -- ha: succ d ≠ 0; goal: ∃ n, succ d = succ n
  tauto           -- True -> done
```


== `one_le_of_ne_zero`

```lean
theorem one_le_of_ne_zero (a : ℕ) (ha : a ≠ 0) : 1 ≤ a := by
  cases a with h hd        -- ha: 0 ≠ 0; goal: 1 ≤ 0
  tauto                    -- False -> True -> done
                           -- ha: succ h ≠ 0; goal: 1 ≤ succ h
  rw [one_eq_succ_zero]    -- succ 0 ≤ succ h
  use h                    -- succ h = succ 0 + h
  rw [succ_add, zero_add]  -- succ h = succ h
  rfl                      -- X = X
```


== `le_mul_right`

Notes: the solution is practically spelled out for you, bummer.

```lean
theorem le_mul_right (a b : ℕ) (h : a * b ≠ 0) : a ≤ a * b := by
  apply mul_left_ne_zero at h        -- h: b ≠ 0
  apply one_le_of_ne_zero at h       -- h: 1 ≤ b
  apply mul_le_mul_right 1 b a at h  -- h: 1 * a ≤ b * a
  rw [one_mul, mul_comm] at h        -- h: a ≤ a * b
  exact h                            -- done
```


== `mul_right_eq_one`

New tactics:
- `have` $arrow$ add new hypotheses

```lean
theorem mul_right_eq_one (x y : ℕ) (h : x * y = 1) : x = 1 := by
  have h2 : x * y ≠ 0       -- subgoal: x * y ≠ 0
  intro hd                  -- hd: x * y = 0; goal: False
  apply zero_ne_one         -- 0 = 1
  rw [← h, ← hd]            -- x * y = x * y
  rfl                       -- X = X
  apply le_mul_right at h2  -- h2: x ≤ x * y
  rw [h] at h2              -- h2: x ≤ 1
  apply le_one at h2        -- h2: x = 0 ∨ x = 1
  cases h2 with hd1 hd2     -- hd1: x = 0; goal: x = 1
  rw [hd1] at h             -- h: 0 * y = 1
  rw [zero_mul] at h        -- h: 0 = 1
  tauto                     -- False -> True -> done
                            -- hd2: x = 1
  exact hd2                 -- done
```


== `mul_ne_zero`

Notes: `tauto` doing some heavy lifting, I didn't even have to use `contrapose!`.

```lean
theorem mul_ne_zero (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
  a * b ≠ 0
:= by
  apply eq_succ_of_ne_zero at ha  -- ha: ∃ n, a = succ n
  apply eq_succ_of_ne_zero at hb  -- hb: ∃ n, b = succ n
  cases a with a_                 -- ha: ∃ n, 0 = succ n
                                  -- subgoal: 0 * b ≠ 0
  tauto                           -- done
                                  -- subgoal: succ a_ * 0 ≠ 0
  cases b with b_                 -- hb: ∃ n, 0 = succ n
  tauto                           -- done
                                  -- subgoal: succ a_ * succ b_ ≠ 0
  decide                          -- succ (succ a_ * b_ + a_) ≠ 0
  tauto                           -- done
```


== `mul_eq_zero`

Notes: while the "model" solution is shorter, I like the use of `contrapose!` here.

```lean
theorem mul_eq_zero (a b : ℕ) (h : a * b = 0) : a = 0 ∨ b = 0 := by
  contrapose! h          -- h: a ≠ 0 ∧ b ≠ 0; goal: a * b ≠ 0
  intro hd               -- hd: a * b = 0; goal: False
  apply mul_ne_zero a b  -- a ≠ 0, then b ≠ 0, and a * b ≠ 0
  repeat tauto           -- done, done, done
```


== `mul_left_cancel`

New tactics:
- `induction b with d hd generalizing c` $arrow$ generalised induction ($c$ is not fixed)

Notes: somewhat tricky, but not too bad.

```lean
theorem mul_left_cancel
  (a b c : ℕ) (ha : a ≠ 0) (h : a * b = a * c) : b = c
:= by
  induction b with d hd generalizing c  -- [base] h: a * 0 = a * c
  rw [mul_zero] at h                    -- h: 0 = a * c
  symm at h                             -- h: a * c = 0
  apply mul_eq_zero at h                -- h: a = 0 ∨ c = 0
  tauto                                 -- done
                                        -- [thus]
                                        -- hd: ∀ (c : ℕ), a * d = a * c → d = c
                                        -- h: a * succ d = a * c
                                        -- [goal] succ d = c
  cases c with e                        -- h: a * succ d = a * 0
                                        -- goal: succ d = 0
  rw [mul_zero] at h                    -- h: a * succ d = 0
  apply mul_eq_zero at h                -- h: a = 0 ∨ succ d = 0
  tauto                                 -- done
                                        -- h: a * succ d = a * succ e
                                        -- goal: succ d = succ e
  repeat rw [succ_eq_add_one] at h      -- h: a * (d + 1) = a * (e + 1)
  repeat rw [mul_add] at h              -- h: a * d + a * 1 = a * e + a * 1
  repeat rw [mul_one] at h              -- h: a * d + a = a * e + a
  apply                                 -- h: a * d = a * e
    add_right_cancel (a * d) (a * e) a at h
  tauto                                 -- done
```


== `mul_right_eq_self`

```lean
theorem mul_right_eq_self
  (a b : ℕ) (ha : a ≠ 0) (h : a * b = a) : b = 1
:= by
  nth_rewrite 2 [← mul_one a] at h  -- h: a * b = a * 1
  exact mul_left_cancel a b 1 ha h  -- done
```
