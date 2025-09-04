#import "common.typ": init, theorem as t
#show: doc => init(doc, 6)


== `add_right_cancel`
#t[$a + n = b + n => a = b$.]

```lean
theorem add_right_cancel (a b n : ℕ) : a + n = b + n → a = b := by
  induction n with d hd  -- [base] a + 0 = b + 0 → a = b
  repeat rw [add_zero]   -- a = b → a = b
  intro h                -- h: a = b
  exact h                -- h = goal
                         -- [thus] hd: a + d = b + d → a = b
                         -- [goal] a + succ d = b + succ d → a = b
  repeat rw [add_succ]   -- succ (a + d) = succ (b + d) → a = b
  intro h                -- h: succ (a + d) = succ (b + d)
  apply hd               -- a + d = b + d
  apply succ_inj         -- succ (a + d) = succ (b + d)
  exact h                -- h = goal
```


== `add_left_cancel`
#t[$n + a = n + b => a = b$.]

```lean
theorem add_left_cancel (a b n : ℕ) : n + a = n + b → a = b := by
  induction n with d hd   -- [base] a + 0 = b + 0 → a = b
  repeat rw [add_comm n]  -- a + n = b + n → a = b
  apply add_right_cancel  -- done
```


== `add_left_eq_self`
#t[$x + y = y => x = 0$.]

Notes: `add_right_cancel` makes the proof just a two-liner; wish I'd remembered to use it.

```lean
theorem add_left_eq_self (x y : ℕ) : x + y = y → x = 0 := by
  induction y with d hd  -- [base] x + 0 = 0 → x = 0
  rw [add_zero]          -- x = 0 → x = 0
  simp                   -- [thus] hd: x + d = d → x = 0
                         -- [goal] x + succ d = succ d → x = 0
  rw [add_succ]          -- succ (x + d) = succ d → x = 0
  intro h                -- h: succ (x + d) = succ d
  apply succ_inj at h    -- h: x + d = d
  apply hd at h          -- h: x = 0
  exact h                -- h = goal
```


== `add_right_eq_self`
#t[$x + y = x => y = 0$.]

```lean
theorem add_right_eq_self (x y : ℕ) : x + y = x → y = 0 := by
  rw [add_comm]           -- y + x = x → y = 0
  apply add_left_eq_self  -- done
```


== `add_right_eq_zero`
#t[if $a + b = 0$ then $a = 0$.]

New tactics:
- `cases` $arrow$ split proof into cases

```lean
theorem add_right_eq_zero (a b : ℕ) : a + b = 0 → a = 0 := by
  cases b with d           -- [1/2] a + 0 = 0 → a = 0
  rw [add_zero]            -- a = 0 → a = 0
  simp                     -- [1/2] done
                           -- [2/2] a + succ d = 0 → a = 0
  intro h                  -- h: a + succ d = 0
  rw [add_succ] at h       -- h: succ (a + d) = 0
  apply succ_ne_zero at h  -- h: False
  trivial                  -- [2/2] done
```


== ` add_left_eq_zero`
#t[if $a + b = 0$ then $b = 0$.]

```lean
theorem add_left_eq_zero (a b : ℕ) : a + b = 0 → b = 0 := by
  rw [add_comm]            -- b + a = 0 → b = 0
  apply add_right_eq_zero  -- done
```
