module

public import CoreLean.SS6a
public import CoreLean.RegMem3
public import CoreLean.RegMem6

@[expose] public section

/-! # `lem:regular-membership`: Pairs Which Are Regular at a Scale Lie in Its Space

BALABAN_CORE.tex (`959793639893`), `lem:regular-membership`: with `C_rm ≔ max{L³B'₂, 1 + 10√N, 2C_dl}`, for a sequence
with the block size `M` and the separation `⩾ 27`, `j ∈ [k]`, `X ⊂ Ω_j`, `X^e` the points within `R₁M₁a_j` of `X`,
`t, n', γ₀ > 0` with `eq:regular-membership-conditions` (`20L⁴Mt ⩽ c'₅`, `M(t + n') ⩽ c_dl`, `√Nt, n' ⩽ 1/512`), and a
pair `(𝐔, 𝐉)`, `𝐔 = e^{ia₀A'}U`, on the bonds of `X` with
(a) `U` the restriction of a gauge field on the bonds of `X^e` satisfying `eq:argument-regular` with `t`,
(b) `a_j‖A'‖_∞, a_j²‖∇_UA'‖_∞ ⩽ n'` on `X`, (c) `𝐉` of the size `γ₀` at scale `j` on `X` with respect to `U`:
the pair, with the real part `U` and the form `A'`, is a representative of `𝔘^c_j(X; α₀, α₁, γ'₀)` for all
`α₀ ⩾ C_rm(t + n')`, `α₁ ⩾ n'`, `γ'₀ ⩾ γ₀`, and `eq:regular-membership-derived` holds.

Lean form (`regular_membership`):
* `prop:landau-variants` enters as the box theorem `RetainedBoxGaugeTheorem hG L m₁ R₁` (`M₁ = L^{m₁}`), with
  `LR₁M₁ ⩽ M` and `M₁ ⩽ M` (the core's `M ⩾ LR₂M₁`, `R₁ ⩽ R₂`, `M₁ ⩽ M`); it is discharged by
  `retained_landau_box_at_least` for `m₁` large.
* (a) is `RetainedBaseFieldBounds` on the fine sites of `X^e = extSet S X (R₁M₁a_j)` for a field `Ue` with values in
  `G` on the bonds of `X^e`, and `U = Ue` on the bonds of `X`: the plaquettes with all corners in `Ω_i` are at most
  `t(a₀/a_i)²` and the currents at the bonds with both ends in `Ω_i` and all plaquettes in `X^e` at most `t a_i^{−3}`,
  for every `i`, which is `eq:argument-regular` with the unit of the lowest layer containing a corner or an end.
* `eq:regular-membership-derived` is `RegularDerivedBounds` on `Z^{∼−2}`, the region of the condition (iv) of
  `def:pair-space` (`DerivedBounds`), in place of the core's `Z^{∼−1}` (see `RegMem2`).
* `X ∈ 𝐃_j` is not used.

Proof: (i) `real_plaq` from (a) at the layer `j` (`X ⊂ Ω_j`), `real_boxes` by `regular_box_gauge` and `boxGauge_of_sub`
(`s/a_j ⩽ 20LM`, `B'₂L³t ⩽ C_rm(t + n') ⩽ B_rα₀`); (ii) is (b); (iii) `plaq_bound` by `space_moved_plaq`
(`t + 10n' ⩽ (1 + 10√N)(t + n')`), `second_size` from (c); (iv) and `eq:regular-membership-derived` by
`regular_derived`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal WalkFamilies

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`lem:regular-membership`** (see the module documentation). -/
theorem regular_membership (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) {m₁ R₁ : ℕ} (hSize : 2 ≤ R₁ * R₀.L ^ m₁) (hBox : RetainedBoxGaugeTheorem hG R₀.L m₁ R₁) :
    ∃ c₅ cdl Crm Cdl : ℝ, 0 < c₅ ∧ 0 < cdl ∧ 0 < Crm ∧ 0 < Cdl ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      27 ≤ S.R → Q.mc ≤ S.mM → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
      m₁ ≤ S.mM → S.L * (R₁ * S.L ^ m₁) ≤ S.L ^ S.mM →
    ∀ {j : ℕ}, j ≤ S.k → ∀ (X : Set (Tor (ellT S.L S.mT))), X ⊆ S.Ω j →
    ∀ {t n' γ₀ : ℝ}, 0 < t → 0 < n' →
      20 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ S.mM * t ≤ c₅ → (S.L : ℝ) ^ S.mM * (t + n') ≤ cdl →
      Real.sqrt N * t ≤ 1 / 512 → n' ≤ 1 / 512 →
    ∀ (q : PairOn (N := N) S X) (U : SupportedConfig S (fineSet S X) N) (A' : XBonds S X → Mat)
      (Ue : Config N (SequenceAverages.N0 S)),
      -- (a)
      (∀ μ x, x ∈ fineSet S (extSet S X ((R₁ * S.L ^ m₁ : ℕ) * sp S.L S.k j)) →
        x + unit _ μ ∈ fineSet S (extSet S X ((R₁ * S.L ^ m₁ : ℕ) * sp S.L S.k j)) → Ue μ x ∈ G.carrier) →
      RetainedBaseFieldBounds (S := S) hG (fineSet S (extSet S X ((R₁ * S.L ^ m₁ : ℕ) * sp S.L S.k j))) Ue t →
      (∀ b : XBonds S X, U b = Ue b.val.1 b.val.2) →
      -- (b)
      (∀ b, A' b ∈ G.lieC) → sp S.L S.k j * sup1On S X (formValue S X A') ≤ n' →
      sp S.L S.k j ^ 2 * supGradOn S X (supportedConfigValue S (fineSet S X) U) (formValue S X A') ≤ n' →
      -- (c)
      (∀ b, q.2 b ∈ G.lieC) →
      IsOfSize S hG Q.βd X (supportedConfigValue S (fineSet S X) U) j γ₀ (formValue S X q.2) →
      -- the representation
      (∀ b, q.1 b = expU ((Complex.I * aC S) • A' b) * U b) →
      RegularDerivedBounds S Q j X Cdl t n' (supportedConfigValue S (fineSet S X) U) (pairConfig S q) ∧
      ∀ α₀ α₁ γ₀' : ℝ, Crm * (t + n') ≤ α₀ → n' ≤ α₁ → γ₀ ≤ γ₀' →
        PairSpaceRep Q j X α₀ α₁ γ₀' q U A' := by
  classical
  obtain ⟨c₅, B₂, hc₅, hB₂, hBG⟩ := regular_box_gauge hG R₀.three_le_L R₀.L_odd hSize hBox
  obtain ⟨cdl, Cdl, hcdl, hCdl, hRD⟩ := regular_derived G hG hGc hconn R₀ hR₀ P₀ hP₀
  set Crm := max ((R₀.L : ℝ) ^ 3 * B₂) (max (1 + 10 * Real.sqrt N) (2 * Cdl)) with hCrm
  have hsN : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
  have hC1 : 1 + 10 * Real.sqrt N ≤ Crm := (le_max_left _ _).trans (le_max_right _ _)
  have hC2 : 2 * Cdl ≤ Crm := (le_max_right _ _).trans (le_max_right _ _)
  have hC3 : (R₀.L : ℝ) ^ 3 * B₂ ≤ Crm := le_max_left _ _
  refine ⟨c₅, cdl, Crm, Cdl, hc₅, hcdl, by linarith only [hC1, hsN], hCdl, ?_⟩
  intro S Q hSL hSame hϱ h27 hmc hM hm₁ hRM j hjk X hXj t n' γ₀ ht hn' h20 hsm hsN' hn's q U A' Ue hUeG hField hUe
    hA'l hA' hDA' hJl hJ hrep
  set Xe := extSet S X ((R₁ * S.L ^ m₁ : ℕ) * sp S.L S.k j) with hXe
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hXXe : X ⊆ Xe := subset_extSet S X (by positivity)
  -- `U = Ue` on the bonds of `X`
  have hval : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → supportedConfigValue S (fineSet S X) U μ x = Ue μ x :=
    fun μ x hx => by
      show (if h : (μ, x) ∈ supportBondSet S (fineSet S X) then U ⟨(μ, x), h⟩ else 1) = Ue μ x
      rw [dite_eq_left (show (μ, x) ∈ supportBondSet S (fineSet S X) from hx)]
      exact hUe ⟨(μ, x), hx⟩
  have hUG : ∀ b, U b ∈ G.carrier := fun b => by
    rw [hUe b]
    exact hUeG b.val.1 b.val.2 (hXXe b.2.1) (hXXe b.2.2)
  -- the plaquettes of `U` on `X`: `t(a₀/a_j)²`
  have hplt : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x →
      hs ((plaq (supportedConfigValue S (fineSet S X) U) μ ν x : Mat) - 1) ≤ t * (a0 S / sp S.L S.k j) ^ 2 :=
    fun μ ν x _ hP => by
      have h3 : x + unit _ ν + unit _ μ ∈ fineSet S X := by rw [add_right_comm]; exact hP.2.2.2
      rw [SmallPlaquettes.plaq_congr _ Ue μ ν x (hval μ x ⟨hP.1, hP.2.1⟩) (hval ν _ ⟨hP.2.1, hP.2.2.2⟩)
        (hval μ _ ⟨hP.2.2.1, h3⟩) (hval ν x ⟨hP.1, hP.2.2.1⟩)]
      have hin : ∀ y ∈ fineSet S X, y ∈ fineSet S Xe ∩ S.toDomSeq.Ω j := fun y hy =>
        ⟨hXXe hy, S.mem_toDomSeq_Ω.mpr (hXj hy)⟩
      exact (hField j hjk).1 μ ν x ⟨hin _ hP.1, hin _ hP.2.1, hin _ hP.2.2.1, hin _ hP.2.2.2⟩
  obtain ⟨hPre, hDB⟩ := hRD S Q hSL hSame hϱ h27 hmc hM hjk X ht hn' hsm q U A' hUG hA'l hrep hplt hA'
  refine ⟨hPre, fun α₀ α₁ γ₀' hα₀ hα₁ hγ => ?_⟩
  have htn : 0 < t + n' := by linarith only [ht, hn']
  have htα : t ≤ α₀ := by nlinarith only [hα₀, hC1, hsN, ht, hn']
  have hα₀p : 0 ≤ α₀ := by linarith only [htα, ht]
  have hsq : 0 ≤ (a0 S / sp S.L S.k j) ^ 2 := sq_nonneg _
  refine ⟨hJl, hrep, hUG, fun μ ν x hμν hP => (hplt μ ν x hμν hP).trans (mul_le_mul_of_nonneg_right htα hsq),
    fun B hB => ?_, hA'l, hA'.trans hα₁, hDA'.trans hα₁, fun μ ν x hμν hP => ?_,
    isOfSize_mono hJ hγ, hDB α₀ ((mul_le_mul_of_nonneg_right hC2 htn.le).trans hα₀)⟩
  · -- (i): the gauges on the boxes
    have hside := boxSide_bounds S hB
    have hgs : gridSide S (S.L ^ S.mM) j = (S.L : ℝ) ^ S.mM * sp S.L S.k j := by
      simp only [gridSide]; push_cast; ring
    have hs0 : 0 ≤ boxSide S j B / sp S.L S.k j := div_nonneg (by linarith only [hside.1, gridSide_pos S S.mM j])
      hspj.le
    have hs20 : boxSide S j B / sp S.L S.k j ≤ 20 * S.L * (S.L : ℝ) ^ S.mM := by
      rw [div_le_iff₀ hspj, mul_assoc, ← hgs]; exact hside.2
    have hL3t : 0 ≤ (S.L : ℝ) ^ 3 * t := by positivity
    have hbud : boxSide S j B / sp S.L S.k j * ((S.L : ℝ) ^ 3 * t) ≤ c₅ := by
      refine (mul_le_mul_of_nonneg_right hs20 hL3t).trans ?_
      refine le_of_eq_of_le ?_ h20
      ring
    have hgauge := hBG S hSL hm₁ hRM hjk hXj Ue ht.le hUeG hField B hB hbud
    have hK : B₂ * (boxSide S j B / sp S.L S.k j) * ((S.L : ℝ) ^ 3 * t) ≤
        boxSide S j B / sp S.L S.k j * Q.Br * α₀ := by
      have hL : (S.L : ℝ) = R₀.L := by exact_mod_cast hSL
      have h1 : (S.L : ℝ) ^ 3 * B₂ * t ≤ Crm * (t + n') := by
        rw [hL]
        have := mul_le_mul_of_nonneg_right hC3 ht.le
        nlinarith only [this, hn', hC1, hsN, hC3]
      have h2 : (S.L : ℝ) ^ 3 * B₂ * t ≤ Q.Br * α₀ := by
        have := Q.one_le_Br
        nlinarith only [h1, hα₀, this, hα₀p]
      have h3 := mul_le_mul_of_nonneg_left h2 hs0
      nlinarith only [h3]
    refine boxGauge_of_sub S (subset_refl _) (fun μ x hx hx' => ?_) (fun _ h => h) (fun _ h => h)
      (BoxGauge.mono hgauge hK)
    exact hval μ _ (box_bond_mem S hB hx hx')
  · -- (iii): the plaquettes of the pair
    have h := space_moved_plaq S j hUG ht.le hplt q A' hrep hn'.le hA' hDA' hsN' hn's hμν hP
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hsq)
    have h1 : t + 10 * n' ≤ (1 + 10 * Real.sqrt N) * (t + n') := by nlinarith only [hsN, ht, hn']
    exact h1.trans ((mul_le_mul_of_nonneg_right hC1 htn.le).trans hα₀)

end RetainedSmallField
end CoreLean

end
