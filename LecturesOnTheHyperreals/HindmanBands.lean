import Mathlib.Data.Nat.Log

namespace Goldblatt.HindmanHyperfinite

/-- The lower endpoint of the kth multiplicative band. -/
def boundary (k : ℕ) : ℕ := 2 ^ (2 ^ k)

/-- For n ≥ 2, the index of the unique band containing n. -/
def band (n : ℕ) : ℕ := Nat.log 2 (Nat.log 2 n)

theorem boundary_band_le {n : ℕ} (hn : 2 ≤ n) : boundary (band n) ≤ n :=
  (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (Nat.pow_log_le_self 2 (Nat.ne_of_gt (Nat.log_pos (by decide) hn)))).trans
      (Nat.pow_log_le_self 2 (by omega))

theorem lt_boundary_band_succ (n : ℕ) : n < boundary (band n + 1) :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) n).trans_le
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
      (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) (Nat.log 2 n)))

theorem boundary_add (k d : ℕ) : boundary (k + d) = boundary k ^ (2 ^ d) := by
  unfold boundary
  rw [Nat.pow_add 2 k d, Nat.pow_mul]

theorem band_eq_of_bounds {k n : ℕ} (hlo : boundary k ≤ n)
    (hhi : n < boundary (k + 1)) : band n = k := by
  have hm := Nat.log_mono_right (b := 2) hlo
  have hlo' : 2 ^ k ≤ Nat.log 2 n := by simpa [boundary] using hm
  have hhi' : Nat.log 2 n < 2 ^ (k + 1) := by
    apply Nat.lt_of_not_ge
    intro h
    have hn : n ≠ 0 := by
      have hp : 0 < boundary k := Nat.pow_pos (by decide)
      omega
    have ht := (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h).trans
      (Nat.pow_log_le_self 2 hn)
    exact (not_le_of_gt hhi) ht
  exact Nat.log_eq_of_pow_le_of_lt_pow hlo' hhi'

private theorem add_le_of_lt_of_mod_eq {a b L : ℕ} (hab : a < b)
    (he : a % L = b % L) : a + L ≤ b := by
  have ha := Nat.mod_add_div a L
  have hb := Nat.mod_add_div b L
  have hdiv : a / L ≤ b / L := Nat.div_le_div_right (Nat.le_of_lt hab)
  have hne : a / L ≠ b / L := by
    intro heq
    rw [he, heq] at ha
    omega
  have hmul := Nat.mul_le_mul_left L (show a / L + 1 ≤ b / L by omega)
  rw [Nat.mul_add, Nat.mul_one] at hmul
  omega

/-- Monochromatic multiplication in the band coloring forces a prescribed power gap. -/
theorem pow_lt_of_same_band_residue {x y L : ℕ} (hx : 2 ≤ x) (hxy : x < y)
    (hL : 2 ≤ L) (hy : band x % L = band y % L)
    (hprod : band x % L = band (x*y) % L) : x ^ (2 ^ (L-1)) < y := by
  have hband : band x ≤ band y := Nat.log_mono_right (Nat.log_mono_right hxy.le)
  have hne : band x ≠ band y := by
    intro h
    have hlo : boundary (band x + 1) ≤ x * y := by
      rw [boundary_add, show 2 ^ (1 : ℕ) = 2 by decide, Nat.pow_two]
      have ht := boundary_band_le (n := y) (by omega)
      rw [← h] at ht
      exact Nat.mul_le_mul (boundary_band_le hx) ht
    have hhi : x * y < boundary ((band x + 1) + 1) := by
      rw [boundary_add, show 2 ^ (1 : ℕ) = 2 by decide, Nat.pow_two]
      have ht := lt_boundary_band_succ y
      rw [← h] at ht
      exact Nat.mul_lt_mul_of_lt_of_lt (lt_boundary_band_succ x) ht
    have hp := band_eq_of_bounds hlo hhi
    rw [hp] at hprod
    have hc : band x + L ≤ band x + 1 :=
      add_le_of_lt_of_mod_eq (Nat.lt_succ_self _) hprod
    omega
  have hgap := add_le_of_lt_of_mod_eq (lt_of_le_of_ne hband hne) hy
  have ht : boundary (band x + L) ≤ boundary (band y) :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hgap)
  have he : band x + L = (band x + 1) + (L - 1) := by omega
  calc
    x ^ (2 ^ (L-1)) < boundary (band x + 1) ^ (2 ^ (L-1)) :=
      Nat.pow_lt_pow_left (lt_boundary_band_succ x) (Nat.ne_of_gt (Nat.pow_pos (by decide)))
    _ = boundary (band x + L) := by
      rw [he]
      exact (boundary_add (band x + 1) (L - 1)).symm
    _ ≤ boundary (band y) := ht
    _ ≤ y := boundary_band_le (by omega)

end Goldblatt.HindmanHyperfinite
