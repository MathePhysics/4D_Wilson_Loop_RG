/-
`prop:sf-bounds`, the step "Hölder moduli" of (v) on the fine lattice: pairs of sites of the cube of the radius
`2a_j` about `y` at a distance below `a_j` lift to the box `Q₂` about `y` in the coordinates of the layer with the
`ℓ¹`-distance kept (`lift_pair`), and `lem:sf-local`(ii), (iii) about `y` give the moduli of `u` and of its first
differences (`SFBHyp.mod_u`, `SFBHyp.mod_du`, for `j(y) ≥ 2` and `g = 0` in the second).
-/
module

public import CoreLean.SFExistence

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity
  SFLocal LocalLaplacian InteriorSchauder

variable (S : SeqDom) {N m : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "NF" => SequenceAverages.N0 S
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option quotPrecheck false in
local notation "jj" => (S.toDomSeq).sc

/-- The fine torus is larger than `6a_j` for `j ≤ k`. -/
lemma six_pow_le_NF {j : ℕ} (hj : j ≤ S.k) : 6 * S.L ^ j ≤ NF := by
  rw [SequenceAverages.N0_eq]
  have h1 : S.L ^ j * S.L ≤ S.L ^ (S.mT + S.k) := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right S.Lpos (by have := S.one_le_mT; omega)
  have := S.three_le_L
  have hp : 0 < S.L ^ j := pow_pos S.Lpos j
  calc 6 * S.L ^ j ≤ 2 * (S.L ^ j * S.L) := by nlinarith
    _ ≤ 2 * S.L ^ (S.mT + S.k) := by omega

/-- An integer congruent to `0` modulo the size of the torus and smaller than it is `0`. -/
lemma int_eq_zero_of_cast {t : ℤ} (h : ((t : ℤ) : ZMod NF) = 0) (hb : |t| < NF) : t = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  obtain ⟨c, rfl⟩ := h
  rcases lt_trichotomy c 0 with hc | hc | hc
  · have : (NF : ℤ) ≤ |(NF : ℤ) * c| := by
      rw [abs_mul, abs_of_pos (by have := SFBounds.three_le_NF S; omega)]
      nlinarith [abs_pos.2 hc.ne]
    linarith
  · simp [hc]
  · have : (NF : ℤ) ≤ |(NF : ℤ) * c| := by
      rw [abs_mul, abs_of_pos (by have := SFBounds.three_le_NF S; omega)]
      nlinarith [abs_pos.2 hc.ne']
    linarith

/-- **The lift of a pair of sites to the box `Q₂` about `y`.** -/
lemma lift_pair {j : ℕ} (hj : j ≤ S.k) {y z z' : Site NF} (hz : (dinf z y : ℝ) < 2 * (S.L : ℝ) ^ j)
    (hz' : (dinf z' y : ℝ) < 2 * (S.L : ℝ) ^ j) (hzz : (d1 z z' : ℝ) < (S.L : ℝ) ^ j) :
    ∃ n n' : Fin 4 → ℤ, castS (n := NF) n = z ∧ castS (n := NF) n' = z' ∧
      InQr ((S.L : ℝ) ^ j)⁻¹ (xbar y) 2 n ∧ InQr ((S.L : ℝ) ^ j)⁻¹ (xbar y) 2 n' ∧
      (∀ ν, InQr ((S.L : ℝ) ^ j)⁻¹ (xbar y) 2 (n + e4 ν)) ∧ (∀ ν, InQr ((S.L : ℝ) ^ j)⁻¹ (xbar y) 2 (n' + e4 ν)) ∧
      l1 (n - n') = d1 z z' := by
  have hL0 : (0 : ℝ) < (S.L : ℝ) ^ j := by have := S.Lpos; positivity
  set φ : Site NF → (Fin 4 → ℤ) := fun w => xbar y + fun ν => (w ν - y ν).valMinAbs
  have hcast : ∀ w, castS (n := NF) (φ w) = w := fun w => by
    funext ν; simp only [φ, castS, Pi.add_apply, Int.cast_add, ZMod.coe_valMinAbs]
    rw [show ((xbar y ν : ℤ) : ZMod NF) = y ν by simp [xbar]]; ring
  have hoff : ∀ w ν, ((φ w ν - xbar y ν : ℤ)) = (w ν - y ν).valMinAbs := fun w ν => by simp [φ]
  have hcd : ∀ w ν, ((w ν - y ν).valMinAbs.natAbs : ℝ) ≤ dinf w y := fun w ν => by
    have := cd_le_dinf w y ν; unfold cd at this; exact_mod_cast this
  -- the integer bounds
  have hdi : ∀ w, (dinf w y : ℝ) < 2 * (S.L : ℝ) ^ j → dinf w y + 1 ≤ 2 * S.L ^ j := fun w hw => by
    have : (dinf w y : ℝ) < ((2 * S.L ^ j : ℕ) : ℝ) := by push_cast; exact hw
    have := Nat.cast_lt.1 this; omega
  have hφbox : ∀ w, (dinf w y : ℝ) < 2 * (S.L : ℝ) ^ j → InQr ((S.L : ℝ) ^ j)⁻¹ (xbar y) 2 (φ w) := by
    intro w hw ν
    unfold tc
    rw [hoff, abs_mul, abs_of_pos (inv_pos.2 hL0), inv_mul_le_iff₀ hL0]
    have h1 := hcd w ν
    have : |(((w ν - y ν).valMinAbs : ℤ) : ℝ)| = ((w ν - y ν).valMinAbs.natAbs : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [this]; linarith
  have hboxe : ∀ w, (dinf w y : ℝ) < 2 * (S.L : ℝ) ^ j → ∀ ν, InQr ((S.L : ℝ) ^ j)⁻¹ (xbar y) 2 (φ w + e4 ν) := by
    intro w hw ν κ
    unfold tc
    have e : ((φ w + e4 ν) κ - xbar y κ : ℤ) = (w κ - y κ).valMinAbs + e4 ν κ := by simp [φ]; ring
    rw [e, abs_mul, abs_of_pos (inv_pos.2 hL0), inv_mul_le_iff₀ hL0]
    have h1 := hcd w κ
    have h2 := hdi w hw
    have h3 : |((e4 ν κ : ℤ) : ℝ)| ≤ 1 := by simp only [e4, Pi.single_apply]; split_ifs <;> simp
    calc |(((w κ - y κ).valMinAbs + e4 ν κ : ℤ) : ℝ)| ≤ |(((w κ - y κ).valMinAbs : ℤ) : ℝ)| + |((e4 ν κ : ℤ) : ℝ)| := by
          push_cast; exact abs_add_le _ _
      _ ≤ (dinf w y : ℝ) + 1 := by
          have : |(((w κ - y κ).valMinAbs : ℤ) : ℝ)| = ((w κ - y κ).valMinAbs.natAbs : ℝ) := by
            rw [Nat.cast_natAbs, Int.cast_abs]
          linarith
      _ ≤ 2 * (S.L : ℝ) ^ j := by exact_mod_cast h2
      _ = (S.L : ℝ) ^ j * 2 := by ring
  refine ⟨φ z, φ z', hcast z, hcast z', hφbox z hz, hφbox z' hz', hboxe z hz, hboxe z' hz', ?_⟩
  · -- the `ℓ¹`-distance
    unfold l1 d1
    push_cast
    refine Finset.sum_congr rfl fun ν _ => ?_
    have hN6 := six_pow_le_NF S hj
    set a := (z ν - y ν).valMinAbs
    set b := (z' ν - y ν).valMinAbs
    set c := (z ν - z' ν).valMinAbs
    have hab : ((φ z - φ z') ν : ℤ) = a - b := by simp [φ, a, b]
    rw [hab]
    have hca : ((a - b - c : ℤ) : ZMod NF) = 0 := by
      simp only [a, b, c, Int.cast_sub, ZMod.coe_valMinAbs]; ring
    have hbd : |a - b - c| < NF := by
      have ha : |a| < 2 * (S.L : ℤ) ^ j := by
        have h1 : (a.natAbs : ℝ) < 2 * (S.L : ℝ) ^ j := lt_of_le_of_lt (hcd z ν) hz
        have h2 : (a.natAbs : ℤ) < 2 * (S.L : ℤ) ^ j := by exact_mod_cast h1
        rwa [Int.abs_eq_natAbs]
      have hb : |b| < 2 * (S.L : ℤ) ^ j := by
        have h1 : (b.natAbs : ℝ) < 2 * (S.L : ℝ) ^ j := lt_of_le_of_lt (hcd z' ν) hz'
        have h2 : (b.natAbs : ℤ) < 2 * (S.L : ℤ) ^ j := by exact_mod_cast h1
        rwa [Int.abs_eq_natAbs]
      have hc : |c| < (S.L : ℤ) ^ j := by
        have h1 : (c.natAbs : ℝ) ≤ d1 z z' := by
          have := Finset.single_le_sum (f := fun ν => cd (z ν - z' ν)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ν)
          unfold d1; unfold cd at this; exact_mod_cast this
        have h2 : (c.natAbs : ℝ) < (S.L : ℝ) ^ j := lt_of_le_of_lt h1 hzz
        have h3 : (c.natAbs : ℤ) < (S.L : ℤ) ^ j := by exact_mod_cast h2
        rwa [Int.abs_eq_natAbs]
      have : |a - b - c| ≤ |a| + |b| + |c| := by
        calc |a - b - c| ≤ |a - b| + |c| := abs_sub _ _
          _ ≤ |a| + |b| + |c| := by linarith [abs_sub a b]
      push_cast at hN6
      have : (5 * S.L ^ j : ℤ) < NF := by
        have : (6 * S.L ^ j : ℤ) ≤ NF := by exact_mod_cast hN6
        have : (0 : ℤ) < S.L ^ j := by have := S.Lpos; positivity
        linarith
      linarith
    have h0 := int_eq_zero_of_cast S hca hbd
    have hac : a - b = c := by linarith
    rw [hac]
    show _ = (((z ν - z' ν).valMinAbs.natAbs : ℕ) : ℝ)
    rw [Nat.cast_natAbs, Int.cast_abs]

namespace SFBHyp

variable {S} {X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ}
  {ΩD : Set (Site (SequenceAverages.N0 S))} {δ₁ Cs CN : ℝ}
  {u f : Fin m → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}
  {g : Fin m → Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}
  {Zu Nu Fu : Fin m → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}
  {Zc : Site (SequenceAverages.N0 S) → (Fin 4 → ℤ) → (VS N m →L[ℝ] VS N m)} {y' : Site (SequenceAverages.N0 S)}
  {F G : ℝ}
  (H : SFBHyp S X α₁ ΩD δ₁ Cs CN u f g Zu Nu Fu Zc y' F G)
include H

/-- **The modulus of `u` on the cube about `y`** (`lem:sf-local`(ii) about `y`, `j(y) ≥ 2`). -/
theorem mod_u [NeZero N] {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {y z z' : Site NF} (hj : 2 ≤ jj y)
    (hz : (dinf z y : ℝ) < 2 * (S.L : ℝ) ^ jj y) (hz' : (dinf z' y : ℝ) < 2 * (S.L : ℝ) ^ jj y)
    (hzz : (d1 z z' : ℝ) < (S.L : ℝ) ^ jj y) :
    √(nsq fun k => u k z - u k z') ≤ Ksfb CN β * (CTh S δ₁ Cs * ((S.L : ℝ) ^ jj y)⁻¹ *
      Real.exp (-phiY S δ₁ y' y) * M0 S Cs y' F G) * ((d1 z z' : ℝ) / (S.L : ℝ) ^ jj y) ^ β := by
  have hN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  have hKb : 0 ≤ Ksfb CN β := by
    unfold Ksfb; have := KH_ge β hβ1; have := KD_ge β hβ0 hβ1; have := H.hCN; positivity
  obtain ⟨Fb, Gb, Hs, hTh⟩ := H.theta_at hj
  obtain ⟨n, n', hn, hn', hQn, hQn', -, -, hl⟩ := lift_pair S ((S.toDomSeq).sc_le y) hz hz' hzz
  have h := Hs.sf_local_ii hβ0 hβ1 (inQr_mono (by norm_num) hQn) (inQr_mono (by norm_num) hQn')
  have hu : ∀ w, (sfData S (jj y) u f g Nu Fu Zc).u w = SFBox.liftM u w := fun w => rfl
  rw [hu, hu, show SFBox.liftM (N := N) u n - SFBox.liftM u n' = SFBox.liftM (fun k x => u k x - u k z') n by
    simp only [SFBox.liftM, hn']; rw [← vecOf_subM], norm_liftM, hn, hl] at h
  have hε : ((S.L : ℝ) ^ jj y)⁻¹ * (d1 z z' : ℝ) = (d1 z z' : ℝ) / (S.L : ℝ) ^ jj y := by ring
  rw [hε] at h
  have hr0 : 0 ≤ ((d1 z z' : ℝ) / (S.L : ℝ) ^ jj y) ^ β := by positivity
  have h2 : Real.sqrt N * √(nsq fun k => u k z - u k z') ≤
      Real.sqrt N * (Ksfb CN β * (CTh S δ₁ Cs * ((S.L : ℝ) ^ jj y)⁻¹ * Real.exp (-phiY S δ₁ y' y) * M0 S Cs y' F G) *
        ((d1 z z' : ℝ) / (S.L : ℝ) ^ jj y) ^ β) := by
    refine h.trans ?_
    calc Ksfb CN β * Th ((S.L : ℝ) ^ jj y)⁻¹ (xbar y) S.L (sfData S (jj y) u f g Nu Fu Zc)
          (Real.sqrt N * ((S.L : ℝ) ^ jj y) ^ 2 * Fb) (Real.sqrt N * (S.L : ℝ) ^ jj y * Gb) *
          ((d1 z z' : ℝ) / (S.L : ℝ) ^ jj y) ^ β
        ≤ Ksfb CN β * (Real.sqrt N * (CTh S δ₁ Cs * ((S.L : ℝ) ^ jj y)⁻¹ * Real.exp (-phiY S δ₁ y' y) *
          M0 S Cs y' F G)) * ((d1 z z' : ℝ) / (S.L : ℝ) ^ jj y) ^ β := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left h2 hN

/-- **The modulus of the first differences of `u` on the cube about `y`** (`lem:sf-local`(iii) about `y`,
`j(y) ≥ 2`, `g = 0`). -/
theorem mod_du [NeZero N] (hg0 : ∀ k μ x, g k μ x = 0) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {y z z' : Site NF}
    (hj : 2 ≤ jj y) (hz : (dinf z y : ℝ) < 2 * (S.L : ℝ) ^ jj y) (hz' : (dinf z' y : ℝ) < 2 * (S.L : ℝ) ^ jj y)
    (hzz : (d1 z z' : ℝ) < (S.L : ℝ) ^ jj y) (ν : Fin 4) :
    √(nsq fun k => (u k (z + unit _ ν) - u k z) - (u k (z' + unit _ ν) - u k z')) ≤
      Ksfb CN β * (CTh S δ₁ Cs * ((S.L : ℝ) ^ jj y)⁻¹ ^ 2 * Real.exp (-phiY S δ₁ y' y) * M0 S Cs y' F G) *
        ((d1 z z' : ℝ) / (S.L : ℝ) ^ jj y) ^ β := by
  have hN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  have hKb : 0 ≤ Ksfb CN β := by
    unfold Ksfb; have := KH_ge β hβ1; have := KD_ge β hβ0 hβ1; have := H.hCN; positivity
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  set c : ℝ := (S.L : ℝ) ^ jj y with hc_def
  have hc : 0 < c := by positivity
  obtain ⟨Fb, Gb, Hs, hTh⟩ := H.theta_at hj
  obtain ⟨n, n', hn, hn', hQn, hQn', hQe, hQe', hl⟩ := lift_pair S ((S.toDomSeq).sc_le y) hz hz' hzz
  have hg0' : ∀ μ w, (sfData S (jj y) u f g Nu Fu Zc).g μ w = 0 := fun μ w => by
    simp only [sfData, SFBox.liftM, hg0, smul_zero]; rfl
  have h := (Hs.sf_local_iii (β := β) (Γ := 0) hβ0 hβ1 le_rfl
    (fun μ w w' _ _ _ => by rw [hg0', hg0', sub_zero, norm_zero]; simp) ν (hQn) (hQe ν) (hQn') (hQe' ν)).2
  simp only [add_zero] at h
  have hdfw : dfw c⁻¹ ν (sfData S (jj y) u f g Nu Fu Zc).u n - dfw c⁻¹ ν (sfData S (jj y) u f g Nu Fu Zc).u n' =
      c • SFBox.liftM (fun k x => (u k (x + unit _ ν) - u k x) - (u k (z' + unit _ ν) - u k z')) n := by
    simp only [dfw, sfData, inv_inv, SFBox.liftM, castS_add_e4, hn, hn']
    rw [← smul_sub, ← vecOf_subM, ← vecOf_subM, ← vecOf_subM]
  rw [hdfw, norm_smul, Real.norm_eq_abs, abs_of_pos hc, norm_liftM, hn, hl] at h
  have hε : c⁻¹ * (d1 z z' : ℝ) = (d1 z z' : ℝ) / c := by ring
  rw [hε] at h
  have h2 : c * (Real.sqrt N * √(nsq fun k => (u k (z + unit _ ν) - u k z) - (u k (z' + unit _ ν) - u k z'))) ≤
      c * (Real.sqrt N * (Ksfb CN β * (CTh S δ₁ Cs * c⁻¹ ^ 2 * Real.exp (-phiY S δ₁ y' y) * M0 S Cs y' F G) *
        ((d1 z z' : ℝ) / c) ^ β)) := by
    refine h.trans ?_
    have hr0 : 0 ≤ ((d1 z z' : ℝ) / c) ^ β := by positivity
    calc Ksfb CN β * Th c⁻¹ (xbar y) S.L (sfData S (jj y) u f g Nu Fu Zc)
          (Real.sqrt N * c ^ 2 * Fb) (Real.sqrt N * c * Gb) * ((d1 z z' : ℝ) / c) ^ β
        ≤ Ksfb CN β * (Real.sqrt N * (CTh S δ₁ Cs * c⁻¹ * Real.exp (-phiY S δ₁ y' y) * M0 S Cs y' F G)) *
          ((d1 z z' : ℝ) / c) ^ β := by gcongr
      _ = _ := by field_simp
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left h2 hc) hN

end SFBHyp

end SFBounds
end CoreLean

end
