module

public import CoreLean.CochainPoincare
public import CoreLean.WilsonLoop.Lattice.TrivialGradient
public import CoreLean.WilsonLoop.Lattice.SitePeriodic

/-!
# Closed `1`-forms on the torus are a gradient plus a constant

The first cohomology of the periodic lattice `Site n = (ℤ/n)⁴`: a `1`-cochain `F` (the value
`F_μ(x)` on the bond `(x, x + e_μ)`) whose circulations around the plaquettes vanish,
`F_μ(x) + F_ν(x + e_μ) = F_ν(x) + F_μ(x + e_ν)`, is the difference of a function plus a constant,
`F_μ(x) = λ(x + e_μ) - λ(x) + c_μ`, with `c_μ` the mean period `n⁻¹Σ_{i<n}F_μ(x + ie_μ)`.  This is
the converse of `D1_one_D0_one`: at the trivial configuration the kernel of the curl `D_1` consists
of the gradients `D_1λ` and the constant forms (Supplement `S-sec:symbols`, "Cosets": the zero
modes of the Hessian at `U = 1`).

The periods `Σ_{i<n}F_μ(x + ie_μ)` of a closed cochain do not depend on `x`; subtracting the mean
periods leaves a closed cochain with vanishing periods, whose integral along the coordinate paths
from the origin (upstream's `Cochain.kap`, on `ℕ⁴`) is a periodic potential.

## Main statements

* `CoreLean.ClosedForms.periods_eq`: the periods of a closed cochain do not depend on the point.
* `CoreLean.ClosedForms.exists_potential_of_closed`: a closed cochain is a difference plus a
  constant.
* `CoreLean.ClosedForms.D1_one_eq_zero_iff`: at `U = 1`, `D_1A = 0` if and only if
  `A = D_1λ + c` with a constant `1`-form `c`.

## References

* Core `def:differences`, `lem:covariance`(iii); Supplement `S-sec:symbols`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace ClosedForms

variable {n : ℕ} {E : Type*} [AddCommGroup E]

/-- A cochain of the torus as a cochain of `ℕ⁴` (upstream's `Cochain.Coch`). -/
def toCoch (F : Fin 4 → Site n → E) : Cochain.Coch E :=
  fun μ a b c d ↦ F μ (Site.ofNat ![a, b, c, d])

/-- The integral of a cochain of the torus along the coordinate paths of `ℕ⁴` from the origin
(`Cochain.kap`). -/
def pathSum (F : Fin 4 → Site n → E) (z : Fin 4 → ℕ) : E :=
  Cochain.kap (toCoch F) (z 0) (z 1) (z 2) (z 3)

variable {F : Fin 4 → Site n → E}

/-- The circulations of a closed cochain, pulled back to `ℕ⁴`, vanish. -/
theorem circ_toCoch (hF : ∀ μ ν x, F μ x + F ν (x + unit n μ) = F ν x + F μ (x + unit n ν))
    (μ ν : Fin 4) (a b c d : ℕ) : Cochain.circ (toCoch F) μ ν a b c d = 0 := by
  have hmv (ρ : Fin 4) : Site.ofNat (n := n) ![(Cochain.mv ρ a b c d).1, (Cochain.mv ρ a b c d).2.1,
      (Cochain.mv ρ a b c d).2.2.1, (Cochain.mv ρ a b c d).2.2.2] =
      Site.ofNat ![a, b, c, d] + unit n ρ := by
    rw [← Site.ofNat_add_single]
    congr 1
    funext ν
    fin_cases ν <;> fin_cases ρ <;> simp [Cochain.mv]
  simp only [Cochain.circ, toCoch, hmv, hF μ ν]
  abel

/-- **The integral along the coordinate paths of a closed cochain is a potential on `ℕ⁴`**. -/
theorem pathSum_add_single (hF : ∀ μ ν x, F μ x + F ν (x + unit n μ) = F ν x + F μ (x + unit n ν))
    (z : Fin 4 → ℕ) (μ : Fin 4) :
    pathSum F (z + Pi.single μ 1) - pathSum F z = F μ (Site.ofNat z) := by
  have hz : Site.ofNat (n := n) z = Site.ofNat ![z 0, z 1, z 2, z 3] := by
    congr 1
    funext ν
    fin_cases ν <;> rfl
  have hc := circ_toCoch hF
  rw [hz]
  fin_cases μ
  · simpa [pathSum, toCoch, hc] using Cochain.kap_step0 (toCoch F) (z 0) (z 1) (z 2) (z 3)
  · simpa [pathSum, toCoch, hc] using Cochain.kap_step1 (toCoch F) (z 0) (z 1) (z 2) (z 3)
  · simpa [pathSum, toCoch, hc] using Cochain.kap_step2 (toCoch F) (z 0) (z 1) (z 2) (z 3)
  · simpa [pathSum, toCoch, hc] using Cochain.kap_step3 (toCoch F) (z 0) (z 1) (z 2) (z 3)

/-- The period `Σ_{i<n}F_μ(x + ie_μ)` of a cochain along the line through `x` in the
direction `μ`. -/
def period (F : Fin 4 → Site n → E) (μ : Fin 4) (x : Site n) : E :=
  ∑ i ∈ range n, F μ (x + i • unit n μ)

/-- **The periods of a closed cochain do not depend on the point**: two parallel lines bound a
cylinder of plaquettes. -/
theorem periods_eq [NeZero n]
    (hF : ∀ μ ν x, F μ x + F ν (x + unit n μ) = F ν x + F μ (x + unit n ν)) (μ : Fin 4)
    (x y : Site n) : period F μ x = period F μ y := by
  have hper : ∀ ν, Function.Periodic (period F μ) (unit n ν) := fun ν x ↦ by
    have e : ∀ i : ℕ, F μ (x + unit n ν + i • unit n μ) - F μ (x + i • unit n μ) =
        F ν (x + (i + 1) • unit n μ) - F ν (x + i • unit n μ) := fun i ↦ by
      have := hF μ ν (x + i • unit n μ)
      rw [succ_nsmul, ← add_assoc, add_right_comm x (unit n ν), sub_eq_sub_iff_add_eq_add,
        add_comm (F ν _), this]
      abel
    rw [← sub_eq_zero, period, period, ← sum_sub_distrib, sum_congr rfl fun i _ ↦ e i,
      sum_range_sub (fun i ↦ F ν (x + i • unit n μ)), nsmul_unit_eq_zero, zero_smul]
    simp
  have := periodic_of_periodic_unit hper (y - x) x
  rw [add_sub_cancel] at this
  exact this.symm

/-- The integral of a closed cochain along a segment of the direction `μ`. -/
theorem pathSum_add_nsmul_single
    (hF : ∀ μ ν x, F μ x + F ν (x + unit n μ) = F ν x + F μ (x + unit n ν))
    (z : Fin 4 → ℕ) (μ : Fin 4) (m : ℕ) :
    pathSum F (z + m • Pi.single μ 1) - pathSum F z =
      ∑ i ∈ range m, F μ (Site.ofNat z + i • unit n μ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ← ih, ← Site.ofNat_add_nsmul_single, ← pathSum_add_single hF, succ_nsmul,
      ← add_assoc]
    abel

/-- **A closed cochain of the torus is a difference plus a constant**: if the circulations
`F_μ(x) + F_ν(x + e_μ) - F_ν(x) - F_μ(x + e_ν)` vanish, then `F_μ(x) = λ(x + e_μ) - λ(x) + c_μ`
for a function `λ` and constants `c_μ` (the mean periods), for values in a vector space over a
field of characteristic zero. -/
theorem exists_potential_of_closed [NeZero n] (𝕜 : Type*) [DivisionRing 𝕜] [CharZero 𝕜]
    [Module 𝕜 E] (hF : ∀ μ ν x, F μ x + F ν (x + unit n μ) = F ν x + F μ (x + unit n ν)) :
    ∃ (l : Site n → E) (c : Fin 4 → E), ∀ μ x, F μ x = l (x + unit n μ) - l x + c μ := by
  set c : Fin 4 → E := fun μ ↦ (n : 𝕜)⁻¹ • period F μ 0
  set G : Fin 4 → Site n → E := fun μ x ↦ F μ x - c μ
  have hG : ∀ μ ν x, G μ x + G ν (x + unit n μ) = G ν x + G μ (x + unit n ν) := fun μ ν x ↦ by
    have := hF μ ν x
    simp only [G]
    rw [sub_add_sub_comm, this, sub_add_sub_comm, add_comm (c ν)]
  have hGper : ∀ μ x, ∑ i ∈ range n, G μ (x + i • unit n μ) = 0 := fun μ x ↦ by
    have hn : (n : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
    simp only [G, c, sum_sub_distrib, sum_const, card_range]
    rw [← period, periods_eq hF μ x 0, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul,
      mul_inv_cancel₀ hn, one_smul, sub_self]
  refine ⟨fun x ↦ pathSum G fun ν ↦ (x ν).val, c, fun μ x ↦ ?_⟩
  suffices h :
      pathSum G (fun ν ↦ (x + unit n μ) ν |>.val) - pathSum G (fun ν ↦ (x ν).val) = G μ x by
    rw [h]
    simp [G]
  set z : Fin 4 → ℕ := fun ν ↦ (x ν).val
  have hval (ν : Fin 4) (hν : ν ≠ μ) : ((x + unit n μ) ν).val = z ν := by
    simp [z, unit, Pi.single_eq_of_ne hν]
  have hlt : (x μ).val < n := ZMod.val_lt _
  rcases (Nat.lt_or_ge ((x μ).val + 1) n) with hμ | hμ
  · -- the bond does not wrap around the torus
    have e : (fun ν ↦ ((x + unit n μ) ν).val) = z + Pi.single μ 1 := by
      funext ν
      by_cases hν : ν = μ
      · subst hν
        simp only [Pi.add_apply, unit, Pi.single_eq_same, z]
        rw [ZMod.val_add_of_lt (by rwa [ZMod.val_one'' (by omega)]), ZMod.val_one'' (by omega)]
      · exact (hval ν hν).trans (by simp [Pi.single_eq_of_ne hν])
    rw [e, pathSum_add_single hG, Site.ofNat_val]
  · -- the bond wraps around: the period vanishes
    have hxμ : (x μ).val = n - 1 := by omega
    set z0 : Fin 4 → ℕ := Function.update z μ 0
    have hz : z = z0 + (n - 1) • Pi.single μ 1 := by
      funext ν
      by_cases hν : ν = μ
      · subst hν
        simp [z0, z, hxμ]
      · simp [z0, Function.update_of_ne hν, Pi.single_eq_of_ne hν]
    have e : (fun ν ↦ ((x + unit n μ) ν).val) = z0 := by
      funext ν
      by_cases hν : ν = μ
      · subst hν
        have hx : x ν = -1 := by
          rw [← ZMod.natCast_zmod_val (x ν), hxμ,
            Nat.cast_sub (NeZero.one_le), ZMod.natCast_self, zero_sub, Nat.cast_one]
        simp [z0, unit, hx]
      · exact (hval ν hν).trans (by simp [z0, Function.update_of_ne hν])
    have h1 := pathSum_add_nsmul_single hG z0 μ n
    rw [hGper, sub_eq_zero] at h1
    have h2 := pathSum_add_single hG (z0 + (n - 1) • Pi.single μ 1) μ
    rw [add_assoc, ← succ_nsmul, Nat.sub_add_cancel NeZero.one_le, h1, ← hz, Site.ofNat_val] at h2
    rw [e]
    exact h2

variable {N : ℕ}

/-- **At the trivial configuration the closed `1`-forms are the gradients plus the constants**
(the converse of `D1_one_D0_one`): `D_1A = 0` if and only if `A = D_1λ + c` for a `0`-form `λ`
and a constant `1`-form `c`, at any spacing `a ≠ 0` (`exists_potential_of_closed`). -/
theorem D1_one_eq_zero_iff [NeZero n] {a : ℂ} (ha : a ≠ 0) {A : Form1 N n} :
    D1 a 1 A = 0 ↔ ∃ (l : Form0 N n) (c : Fin 4 → Matrix (Fin N) (Fin N) ℂ),
      A = D0 a 1 l + fun μ _ ↦ c μ := by
  constructor
  · intro h
    have hc : ∀ μ ν x, A μ x + A ν (x + unit n μ) = A ν x + A μ (x + unit n ν) := fun μ ν x ↦ by
      have e := congrFun (congrFun (congrFun h μ) ν) x
      simp only [D1, Dfw, Pi.one_apply, Ad_one, Pi.zero_apply, ← smul_sub, smul_eq_zero,
        inv_eq_zero, ha, false_or, sub_eq_zero] at e
      rw [← sub_eq_zero] at e ⊢
      rw [← e]
      abel
    obtain ⟨l, c, hl⟩ := exists_potential_of_closed ℂ hc
    refine ⟨a • l, c, funext fun μ ↦ funext fun x ↦ ?_⟩
    simp only [hl μ x, D0, Dfw, Pi.one_apply, Ad_one, Pi.add_apply, Pi.smul_apply, ← smul_sub,
      smul_smul, inv_mul_cancel₀ ha, one_smul]
  · rintro ⟨l, c, rfl⟩
    funext μ ν x
    have h0 := congrFun (congrFun (congrFun (D1_one_D0_one a a l) μ) ν) x
    simp only [D1, Dfw, Pi.add_apply, Pi.one_apply, Ad_one, Pi.zero_apply] at h0 ⊢
    rw [← h0]
    simp only [add_sub_add_right_eq_sub]

end ClosedForms

end CoreLean
