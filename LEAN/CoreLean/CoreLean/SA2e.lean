module

public import CoreLean.VW1a
public import CoreLean.SA2d

@[expose] public section

/-! # `lem:space-admissible`, SA2e: the Hölder numbers with the transports of the moved configuration

The unit change of the Hölder quotients (from the scale `n + 1` and the exponent `β_d` to the scale `j ≤ n` and the
exponent `β ≤ β_d`, the pairs at the distance `d ≤ L^j`), and the comparison of the Hölder numbers of `𝔔^γ_v` formed
with the transports of `e^{iB}U` with those formed with the transports of `U`: they exceed them by at most
`12L^jε` times the bound of the supremum.
* `holder_factor`, `holder_factor_len`, `holdIn_move_le`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity Transports AverageHolo

/-- `(d/L^j)^{-β}(d/L')^{β_d} ≤ 1` for `1 ≤ d ≤ L^j ≤ L'` and `0 ≤ β ≤ β_d`. -/
lemma holder_factor {d Lj L' β βd : ℝ} (hd : 0 < d) (hdL : d ≤ Lj) (hLL : Lj ≤ L') (hβ : 0 ≤ β) (hββ : β ≤ βd) :
    (d / Lj) ^ (-β) * (d / L') ^ βd ≤ 1 := by
  have hLj : 0 < Lj := hd.trans_le hdL
  have hu0 : 0 < d / Lj := div_pos hd hLj
  have hu1 : d / Lj ≤ 1 := (div_le_one hLj).2 hdL
  have h1 : (d / L') ^ βd ≤ (d / Lj) ^ βd :=
    Real.rpow_le_rpow (div_pos hd (hLj.trans_le hLL)).le (div_le_div_of_nonneg_left hd.le hLj hLL) (hβ.trans hββ)
  have h2 : (d / Lj) ^ (-β) ≤ (d / Lj) ^ (-βd) :=
    Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by linarith)
  have h3 : (d / Lj) ^ (-βd) * (d / Lj) ^ βd = 1 := by
    rw [Real.rpow_neg hu0.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hu0 _).ne']
  calc (d / Lj) ^ (-β) * (d / L') ^ βd ≤ (d / Lj) ^ (-βd) * (d / Lj) ^ βd :=
        mul_le_mul h2 h1 (Real.rpow_nonneg (div_pos hd (hLj.trans_le hLL)).le _)
          (Real.rpow_nonneg hu0.le _)
    _ = 1 := h3

/-- `(d/L^j)^{-β}d ≤ L^j` for `0 < d ≤ L^j` and `0 ≤ β ≤ 1`. -/
lemma holder_factor_len {d Lj β : ℝ} (hd : 0 < d) (hdL : d ≤ Lj) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (d / Lj) ^ (-β) * d ≤ Lj := by
  have hLj : 0 < Lj := hd.trans_le hdL
  have hu0 : 0 < d / Lj := div_pos hd hLj
  have hu1 : d / Lj ≤ 1 := (div_le_one hLj).2 hdL
  have h2 : (d / Lj) ^ (-β) ≤ (d / Lj) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by linarith)
  rw [Real.rpow_neg_one, inv_div] at h2
  calc (d / Lj) ^ (-β) * d ≤ Lj / d * d := mul_le_mul_of_nonneg_right h2 hd.le
    _ = Lj := by field_simp

variable {N : ℕ} {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)

/-- **The Hölder number with the transports of `e^{iB}U`** is at most `h + 12L^jε g` in the unit `a_j`, if the
quotients formed with the transports of `U` are at most `h`, the values at most `g`, and the exponents of the bonds of
`X` relative to `U` at most `ε`. -/
theorem holdIn_move_le (G : GaugeGroup N) (j : ℕ) (Ur : Config N (SequenceAverages.N0 S))
    (B : Fin 4 → Fine → Mat) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {ι : Type*} [Finite ι] (f : ι → Fine → Mat)
    (P : ι → Fine → Prop) (X : Set Fine) {g h ε : ℝ} (hg0 : 0 ≤ g) (hh0 : 0 ≤ h) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 32)
    (hLε : 6 * ((S.L : ℝ) ^ j * ε) ≤ 1 / 2)
    (hU : ∀ t : Bond (SequenceAverages.N0 S), t.site ∈ X → t.plus ∈ X → Ur.val t ∈ G.carrier)
    (hY : ∀ t : Bond (SequenceAverages.N0 S), t.site ∈ X → t.plus ∈ X → ‖Yb Ur B t‖ ≤ ε)
    (hsup : ∀ i x, P i x → sp S.L S.k j ^ 2 * ‖f i x‖ ≤ g)
    (hhol : ∀ i x x' (γ : List (Bond (SequenceAverages.N0 S))), P i x → P i x' → x ≠ x' →
      Blocks.d1 x x' ≤ S.L ^ j → IsShortest x x' γ → pathIn X γ →
      sp S.L S.k j ^ 2 * (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) * ‖Ad (Ur.hol γ) (f i x') - f i x‖) ≤ h) :
    sp S.L S.k j ^ 2 * holdIn j (moveC Ur B) β f P X ≤ h + 12 * ((S.L : ℝ) ^ j * ε) * g := by
  have hsp : 0 < sp S.L S.k j := by
    simp only [sp]; have := eta_pos (k := S.k) S.Lpos; have : 0 < S.L := S.Lpos; positivity
  have hsp2 : 0 < sp S.L S.k j ^ 2 := by positivity
  rw [mul_comm, ← le_div_iff₀ hsp2]
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨⟨i, x, x', γ⟩, ⟨hPx, hPx', hne, hd, hγ, hpath⟩, rfl⟩
  rw [le_div_iff₀ hsp2]
  simp only [holdTerm]
  have hd0 : (0 : ℝ) < Blocks.d1 x x' := by exact_mod_cast Transports.d1_pos hne
  have hdL : (Blocks.d1 x x' : ℝ) ≤ (S.L : ℝ) ^ j := by exact_mod_cast hd
  have hlen : (γ.length : ℝ) = Blocks.d1 x x' := by exact_mod_cast hγ.2.2
  have hUγ : ∀ t ∈ γ, Ur.val t ∈ G.carrier := fun t ht => hU t (hpath t ht).1 (hpath t ht).2
  have hYγ : ∀ t ∈ γ, ‖Yb Ur B t‖ ≤ ε := fun t ht => hY t (hpath t ht).1 (hpath t ht).2
  have hlenε : 6 * γ.length * ε ≤ 1 / 2 := by
    rw [hlen]
    calc 6 * (Blocks.d1 x x' : ℝ) * ε = 6 * ((Blocks.d1 x x' : ℝ) * ε) := by ring
      _ ≤ 6 * ((S.L : ℝ) ^ j * ε) := by gcongr
      _ ≤ 1 / 2 := hLε
  have hdiff := norm_Ad_hol_move_sub_le G Ur B hε0 hε γ hUγ hYγ hlenε (f i x')
  rw [hlen] at hdiff
  have htri : ‖Ad ((moveC Ur B).hol γ) (f i x') - f i x‖ ≤
      ‖Ad (Ur.hol γ) (f i x') - f i x‖ + 12 * (Blocks.d1 x x' : ℝ) * ε * ‖f i x'‖ := by
    calc ‖Ad ((moveC Ur B).hol γ) (f i x') - f i x‖ =
        ‖(Ad ((moveC Ur B).hol γ) (f i x') - Ad (Ur.hol γ) (f i x')) + (Ad (Ur.hol γ) (f i x') - f i x)‖ := by
          congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  set w := ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) with hw
  have hw0 : 0 ≤ w := Real.rpow_nonneg (div_pos hd0 (hd0.trans_le hdL)).le _
  have hlenf := holder_factor_len hd0 hdL hβ0 hβ1
  rw [← hw] at hlenf
  have h1 := hhol i x x' γ hPx hPx' hne hd hγ hpath
  rw [← hw] at h1
  have h2 := hsup i x' hPx'
  have hfn := norm_nonneg (f i x')
  calc w * ‖Ad ((moveC Ur B).hol γ) (f i x') - f i x‖ * sp S.L S.k j ^ 2 ≤
      (w * (‖Ad (Ur.hol γ) (f i x') - f i x‖ + 12 * (Blocks.d1 x x' : ℝ) * ε * ‖f i x'‖)) * sp S.L S.k j ^ 2 := by
        gcongr
    _ = sp S.L S.k j ^ 2 * (w * ‖Ad (Ur.hol γ) (f i x') - f i x‖) +
        12 * ε * (w * (Blocks.d1 x x' : ℝ)) * (sp S.L S.k j ^ 2 * ‖f i x'‖) := by ring
    _ ≤ h + 12 * ε * ((S.L : ℝ) ^ j) * g := by
        gcongr
    _ = h + 12 * ((S.L : ℝ) ^ j * ε) * g := by ring

end WalkFamilies
end CoreLean

end
