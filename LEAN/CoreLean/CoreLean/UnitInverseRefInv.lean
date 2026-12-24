module

public import CoreLean.UnitInverseGamFam

@[expose] public section

/-! # `lem:unit-inverse-walks`(i): the local inverse at the pair `(e^{ia₀𝐁}, 0)`

BALABAN_CORE.tex, l. 10763, with the shift of `UnitInverseWalksT`. The local operator on the bonds `S_□` of `S` with
the first ends in `□̃⁰` is `F'_□ = 1_{S_□}(Γ_sπ + x + (1 − π))1_{S_□}` (`FSqG`, with `Γ_s = Σ'_{I_□}𝒦_ι` the terms
kept); on the `𝔤^c`-valued functions it is `F^U_□`. At `𝐔₁ = e^{ia₀𝐁}` it is the compression of
`A = x + Γ₁π + (1 − π)`, `Γ₁ = Σ_ι𝒦_ι(𝐔₁, 0)`, minus the long terms (`entry_A_sub_F`); `A` has the kernel
`gKer Γ₁ + (x + 1)P_{Wᗮ}` (`entry_shift`), which is `𝒯₀ + 𝒯₁` with `𝒯₀ = gKer Γ₀ + (x + 1)P_{Wᗮ}` at `𝐔₀ = 1` (real and
coercive with `γ_f` by the hypotheses on `Γ₀`) and `𝒯₁ = gKer(Γ₁ - Γ₀)` (entries from the lemma of Schwarz).
`unit_ref_core` takes the operators `Γ₀`, `Γ₁`, `Γ_s` with the bounds of their entries and gives, by
`unit_local_inverse`, the inverse on `S_□`, its entries `√N(2/γ_f)e^{-θd}`, and the positivity `¾γ_f`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity BlockFormDirichlet KernelEmbed
open scoped Classical

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {G : GaugeGroup N}
  (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Dat" => (LBond S → Mat) →L[ℂ] (LBond S → Mat)

/-- **The shifted local operator** `1_{S_□}(Γ_sπ + x + (1 − π))1_{S_□}`. -/
def FSqG (Sq : Set (LBond S)) (Γs : Dat) (x : ℝ) : Dat :=
  (restrBonds Sq).comp ((Γs.comp (projD hG S) +
    (((x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (LBond S → Mat) +
      (ContinuousLinearMap.id ℂ (LBond S → Mat) - projD hG S))).comp (restrBonds Sq))

/-- The operator `x + Γπ + (1 − π)` whose compression `FSqG` is, up to the long terms. -/
def Ashift (Γ : Dat) (x : ℝ) : Dat :=
  ((x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (LBond S → Mat) + Γ.comp (projD hG S) +
    (ContinuousLinearMap.id ℂ (LBond S → Mat) - projD hG S)

/-- **The entries of `A - F'_□`** at the bonds of `S_□` are those of the long terms, applied to `πZ`. -/
lemma entry_A_sub_F (Sq Bq : Set (LBond S)) (hSB : Sq ⊆ Bq) (Γ Γs : Dat) (x : ℝ) {c c' : LBond S} (hc : c ∈ Sq)
    (hc' : c' ∈ Sq) (Z : Mat) :
    entry (Ashift hG Γ x - FSqG hG Sq Γs x) c c' Z =
      entry ((restrBonds Bq).comp (Γ.comp (restrBonds Bq)) - (restrBonds Bq).comp (Γs.comp (restrBonds Bq))) c c'
        (piProj hG Z) := by
  rw [entry_sub, entry_sub, FSqG, entry_restr_mem Sq _ hc hc', entry_restr_mem Bq _ (hSB hc) (hSB hc'),
    entry_restr_mem Bq _ (hSB hc) (hSB hc')]
  unfold Ashift entry
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, Pi.add_apply, projD_single hG]
  abel

omit [NeZero N] in
/-- The sums over a `Finset` of a set of bonds are the sums over its bonds. -/
lemma sum_s_eq {R : Set (LBond S)} [Fintype R] (s : Finset R) {M : Type*} [AddCommMonoid M] (g : LBond S → M) :
    ∑ k : s, g k.1.1 = ∑ c ∈ Finset.univ.filter (· ∈ sBonds s), g c := by
  refine Finset.sum_bij (fun k _ => k.1.1) (fun k _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_sBonds s k⟩)
    (fun k _ k' _ h => val_val_injective s h) (fun c hc => ?_) (fun k _ => rfl)
  exact ⟨sElem s (Finset.mem_filter.1 hc).2, Finset.mem_univ _, rfl⟩

omit [NeZero N] in
/-- **`lem:local-inverse`(i) in the distance `dB`**: a kernel on a set of bonds with entries `εe^{-δ'd}` and row sums
`K'` at the rate `δ'/2` has the conjugated norms at most `K'ε` for the rates up to `δ'/2`. -/
lemma pert_opBound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (W : Submodule ℂ V) (R : Set (LBond S)) [Fintype R] (P : R → R → (W →L[ℂ] W)) {ε δ' K' : ℝ}
    (hε : 0 ≤ ε)
    (hPv : ∀ c c' (v : W), ‖P c c' v‖ ≤
      ε * Real.exp (-(δ' * dB S (layerInitialCenter c.val) (layerInitialCenter c'.val))) * ‖v‖)
    (hrow : ∀ c : R, ∑ c' : R,
      Real.exp (-(δ' / 2) * dB S (layerInitialCenter c.val) (layerInitialCenter c'.val)) ≤ K')
    (y : Bp S) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ δ' / 2) :
    OpBound (V := W) (conjKer (V := W) r (fun c : R => dB S (layerInitialCenter c.val) y) P) (K' * ε) := by
  letI : PseudoMetricSpace (Bp S) := bpMetric S
  let fe : R → Bp S := fun c => layerInitialCenter c.val
  have hdist : ∀ c c' : R, dist (fe c) (fe c') = dB S (layerInitialCenter c.val) (layerInitialCenter c'.val) :=
    fun _ _ => rfl
  have hP' : ∀ c c' : R, ‖P c c'‖ ≤ ε * Real.exp (-δ' * dist (fe c) (fe c')) := fun c c' => by
    rw [hdist, neg_mul]
    exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) (hPv c c')
  have hrow' : ∀ c : R, ∑ c' : R, Real.exp (-(δ' / 2) * dist (fe c) (fe c')) ≤ K' := fun c => hrow c
  exact local_inverse_i fe hε hrow' P hP' y h0 h1

omit [NeZero N] in
/-- The row sums over the bonds of `S` (at most four at a first end) at the rate `αδ`, in the distance `dB`. -/
lemma row_sum_dB (Sbs : Set (LBond S)) [Fintype Sbs] (n : ℕ) (hSbsn : ∀ c ∈ Sbs, c.1.1 = n)
    (hRM : S.L ≤ S.R * S.L ^ S.mM) {δ r : ℝ} (hδ : 0 < δ) (hr : r = δ / 2)
    (hr1 : (S.toContSeq).r1 (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (c : Sbs) :
    ∑ c' : Sbs, Real.exp (-r * dB S (layerInitialCenter c.val) (layerInitialCenter c'.val)) ≤
      4 * (S.toContSeq).c1 (1 / 2) δ := by
  have h := row_sum_le S Sbs 4 (fiber_card_le_four S hRM Sbs n hSbsn) (by norm_num : (0 : ℝ) < 1 / 2) hδ hr1 c
  refine le_of_eq_of_le (Finset.sum_congr rfl fun c' _ => ?_) (by exact_mod_cast h)
  rw [hr]
  ring_nf

/-- **The local inverse at the pair `(e^{ia₀𝐁}, 0)`** (`lem:unit-inverse-walks`(i), core l. 10763), from the operators
`Γ₀ = Γ(1, 0)`, `Γ₁ = Γ(e^{ia₀𝐁}, 0)` and the terms kept `Γ_s`, with the bounds of their entries. -/
theorem unit_ref_core (Sbs : Set (LBond S)) [Fintype Sbs] (n : ℕ) (hSbsn : ∀ c ∈ Sbs, c.1.1 = n)
    (hRM : S.L ≤ S.R * S.L ^ S.mM) (q : Cube S hM hR) (Γ₀ Γ₁ Γs : Dat)
    (hΓ₀c : ∀ f c, Γ₀ f c ∈ G.lieC) (hΓ₁c : ∀ f c, Γ₁ f c ∈ G.lieC) (hΓ₁₀c : ∀ f c, (Γ₁ - Γ₀) f c ∈ G.lieC)
    {δU D ε₁ εE γf x : ℝ} (hδU : 0 < δU) (hD0 : 0 ≤ D) (hε₁ : 0 ≤ ε₁) (hεE : 0 ≤ εE) (hγf : 0 < γf)
    (hγf1 : γf ≤ 1) (hx : 0 ≤ x)
    (hent0 : ∀ c c' (Z : Mat), ‖entry Γ₀ c c' Z‖ ≤ D * Real.exp (-(δU * S.dF (cm c) (cm c'))) * ‖Z‖)
    (hsch : ∀ c c' (Z : Mat), ‖entry (Γ₁ - Γ₀) c c' Z‖ ≤ ε₁ * Real.exp (-(δU * S.dF (cm c) (cm c'))) * ‖Z‖)
    (htr : ∀ c ∈ {c | c ∈ Sbs ∧ cm c ∈ enl q 0}, ∀ c' ∈ {c | c ∈ Sbs ∧ cm c ∈ enl q 0}, ∀ W : Mat,
      ‖entry ((restrBonds {c | c ∈ Sbs ∧ cm c ∈ enl q 0}).comp
          (Γ₁.comp (restrBonds {c | c ∈ Sbs ∧ cm c ∈ enl q 0})) -
        (restrBonds {c | c ∈ Sbs ∧ cm c ∈ enl q 0}).comp
          (Γs.comp (restrBonds {c | c ∈ Sbs ∧ cm c ∈ enl q 0}))) c c' W‖ ≤
        εE * Real.exp (-(δU / 2 * S.dF (cm c) (cm c'))) * ‖W‖)
    (hlie0 : ∀ f : LBond S → Mat, (∀ c, f c ∈ G.lie) → ∀ c, Γ₀ f c ∈ G.lie)
    (hpos0 : ∀ f : LBond S → Mat, (∀ c, f c ∈ G.lie) → (∀ c, c ∉ Sbs → f c = 0) →
      γf * ∑ c : Sbs, hs2 (f c.1) ≤ (∑ c : Sbs, ntr (f c.1 * Γ₀ f c.1)).re)
    (hsmT : 4 * (S.toContSeq).c1 (1 / 2) δU * (Real.sqrt N * ε₁) ≤ γf / 8)
    (hsmE : 4 * (S.toContSeq).c1 (1 / 2) (δU / 2) * (Real.sqrt N * εE) ≤ γf / 8)
    (hr1 : (S.toContSeq).r1 (1 / 2) (δU / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr2 : (S.toContSeq).r1 (1 / 2) δU ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) :
    let Sq : Set (LBond S) := {c | c ∈ Sbs ∧ cm c ∈ enl q 0}
    let θ := min (δU / 4) (min (δU / 2)
      (γf * δU / (6 * ((x + Real.sqrt N * D) + (x + 1)) * (4 * (S.toContSeq).c1 (1 / 2) (δU / 2)))))
    ∃ Γ : Dat, (FSqG hG Sq Γs x).comp Γ = restrBonds Sq ∧ Γ.comp (FSqG hG Sq Γs x) = restrBonds Sq ∧
      Γ.comp (restrBonds Sq) = Γ ∧ (restrBonds Sq).comp Γ = Γ ∧
      (∀ c c' Z, ‖entry Γ c c' Z‖ ≤ Real.sqrt N * (2 / γf * Real.exp (-(θ * S.dF (cm c) (cm c')))) * ‖Z‖) ∧
      ∀ f : LBond S → Mat, 3 / 4 * γf * ∑ c ∈ Finset.univ.filter (· ∈ Sq), hs2 (f c) ≤
        (∑ c ∈ Finset.univ.filter (· ∈ Sq), ntr ((f c).conjTranspose * FSqG hG Sq Γs x f c)).re := by
  intro Sq θ
  have hdist : ∀ c c' : Sbs, dB S (layerInitialCenter c.val) (layerInitialCenter c'.val) = S.dF (cm c.1) (cm c'.1) :=
    fun c c' => by unfold dB; rw [layerInitialCenter_val S hRM, layerInitialCenter_val S hRM]
  -- the reference kernel
  have hdecay : ∀ c p : Sbs, ‖gKer (R := Sbs) hG Γ₀ hΓ₀c x c p‖ ≤ (x + Real.sqrt N * D) *
      Real.exp (-(δU * dB S (layerInitialCenter c.val) (layerInitialCenter p.val))) := by
    intro c p
    rw [hdist]
    have hd0 : 0 ≤ S.dF (cm c.1) (cm p.1) := S.dF_nonneg _ _
    have he1 : Real.exp (-(δU * S.dF (cm c.1) (cm p.1))) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have he0 := Real.exp_pos (-(δU * S.dF (cm c.1) (cm p.1)))
    have hsD : 0 ≤ Real.sqrt N * D := by positivity
    have hcoef : (if c = p then x else 0) + Real.sqrt N * (D * Real.exp (-(δU * S.dF (cm c.1) (cm p.1)))) ≤
        (x + Real.sqrt N * D) * Real.exp (-(δU * S.dF (cm c.1) (cm p.1))) := by
      split_ifs with hcp
      · subst hcp
        rw [S.dF_self, mul_zero, neg_zero, Real.exp_zero]
        nlinarith
      · nlinarith
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    exact (norm_gKer_apply_le hG Γ₀ hΓ₀c hx c p (b := D * Real.exp (-(δU * S.dF (cm c.1) (cm p.1))))
      (by positivity) (fun Z => hent0 c.1 p.1 Z) v).trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))
  have hreal := gKer_real (R := Sbs) hG Γ₀ hΓ₀c x hlie0
  have hpos := gKer_pos (R := Sbs) hG Γ₀ hΓ₀c hx hpos0
  -- the perturbation
  have hdiff : gKer (R := Sbs) hG Γ₁ hΓ₁c x - gKer (R := Sbs) hG Γ₀ hΓ₀c x = gKer (R := Sbs) hG (Γ₁ - Γ₀) hΓ₁₀c 0 :=
    gKer_sub hG Γ₁ Γ₀ hΓ₁c hΓ₀c hΓ₁₀c x
  have hεT : 0 ≤ Real.sqrt N * ε₁ := by positivity
  have hS : ∀ c c' : Sbs, ∀ v : lieCE hG, ‖gKer (R := Sbs) hG (Γ₁ - Γ₀) hΓ₁₀c 0 c c' v‖ ≤
      Real.sqrt N * ε₁ * Real.exp (-(δU * dB S (layerInitialCenter c.val) (layerInitialCenter c'.val))) * ‖v‖ := by
    intro c c' v
    have h := norm_gKer_apply_le hG (Γ₁ - Γ₀) hΓ₁₀c le_rfl c c'
      (b := ε₁ * Real.exp (-(δU * S.dF (cm c.1) (cm c'.1)))) (by positivity) (fun Z => hsch c.1 c'.1 Z) v
    simp only [ite_self, zero_add] at h
    rw [hdist]
    refine h.trans (le_of_eq ?_)
    ring
  have hrowT : ∀ c : Sbs, ∑ c' : Sbs,
      Real.exp (-(δU / 2) * dB S (layerInitialCenter c.val) (layerInitialCenter c'.val)) ≤
        4 * (S.toContSeq).c1 (1 / 2) δU := fun c =>
    row_sum_dB Sbs n hSbsn hRM hδU rfl hr2 c
  have hpert : ∀ (y : Bp S) (r : ℝ), 0 ≤ r → r ≤ δU / 4 →
      OpBound (V := lieCE hG) (conjKer (V := lieCE hG) r (fun c : Sbs => dB S (layerInitialCenter c.val) y)
        (gKer (R := Sbs) hG Γ₁ hΓ₁c x - gKer (R := Sbs) hG Γ₀ hΓ₀c x)) (γf / 8) := by
    intro y r h0 h1
    rw [hdiff]
    have h := pert_opBound (lieCE hG) Sbs (gKer (R := Sbs) hG (Γ₁ - Γ₀) hΓ₁₀c 0)
      (ε := Real.sqrt N * ε₁) (δ' := δU) (K' := 4 * (S.toContSeq).c1 (1 / 2) δU) hεT hS hrowT y h0 (by linarith)
    exact OpBound.mono' h (by linarith [hsmT])
  -- the compression
  let s : Finset Sbs := Finset.univ.filter fun c : Sbs => cm c.1 ∈ enl q 0
  have hsB : sBonds s = Sq := by
    ext c
    simp only [sBonds, s, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
  have hFl : (restrBonds (sBonds s)).comp (FSqG hG Sq Γs x) = FSqG hG Sq Γs x := by
    rw [hsB, FSqG, ← ContinuousLinearMap.comp_assoc, restr_idem]
  have hFr : (FSqG hG Sq Γs x).comp (restrBonds (sBonds s)) = FSqG hG Sq Γs x := by
    rw [hsB, FSqG, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, restr_idem]
  have hAk : ∀ (k k' : s) (Z : Mat),
      (embK (lieCE hG) (gKer (R := Sbs) hG Γ₁ hΓ₁c x) + compK (lieCE hG) (x + 1) :
        Sbs → Sbs → (EuclideanSpace ℂ (Fin N × Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N × Fin N))) k.1 k'.1
        (flat Z) = flat (entry (Ashift hG Γ₁ x) k.1.1 k'.1.1 Z) := fun k k' Z => entry_shift hG Γ₁ hΓ₁c x k.1 k'.1 Z
  -- the long terms
  have hSB : Sq ⊆ Sq := subset_rfl
  have hE : ∀ k k' : s, ‖uKer s (Ashift hG Γ₁ x - FSqG hG Sq Γs x) k k'‖ ≤
      Real.sqrt N * εE * Real.exp (-(δU / 2 * dB S (layerInitialCenter k.1.1) (layerInitialCenter k'.1.1))) := by
    intro k k'
    have hk : k.1.1 ∈ Sq := hsB ▸ mem_sBonds s k
    have hk' : k'.1.1 ∈ Sq := hsB ▸ mem_sBonds s k'
    have h := norm_uKer_le_proj hG s (Ashift hG Γ₁ x - FSqG hG Sq Γs x)
      ((restrBonds Sq).comp (Γ₁.comp (restrBonds Sq)) - (restrBonds Sq).comp (Γs.comp (restrBonds Sq))) k k'
      (b := εE * Real.exp (-(δU / 2 * S.dF (cm k.1.1) (cm k'.1.1)))) (by positivity)
      (fun Z => entry_A_sub_F hG Sq _ hSB Γ₁ Γs x hk hk' Z) (fun W => htr k.1.1 hk k'.1.1 hk' W)
    rw [hdist]
    exact h.trans (le_of_eq (by ring))
  have hrowK : ∀ c : Sbs, ∑ c' : Sbs,
      Real.exp (-(δU / 4) * dB S (layerInitialCenter c.val) (layerInitialCenter c'.val)) ≤
        4 * (S.toContSeq).c1 (1 / 2) (δU / 2) := fun c =>
    row_sum_dB Sbs n hSbsn hRM (half_pos hδU) (by ring) hr1 c
  have hrowE : ∀ c : Sbs, ∑ c' : Sbs,
      Real.exp (-(δU / 2 / 2) * dB S (layerInitialCenter c.val) (layerInitialCenter c'.val)) ≤
        4 * (S.toContSeq).c1 (1 / 2) (δU / 2) := fun c =>
    row_sum_dB Sbs n hSbsn hRM (half_pos hδU) rfl hr1 c
  have hc1 : 0 < 4 * (S.toContSeq).c1 (1 / 2) (δU / 2) :=
    mul_pos (by norm_num) (c1_pos S (by norm_num) (half_pos hδU))
  obtain ⟨⟨Γ, h1, h2, h3, h4, h5⟩, hposF⟩ := unit_local_inverse (R := Sbs) s hG (gKer (R := Sbs) hG Γ₀ hΓ₀c x)
    (gKer (R := Sbs) hG Γ₁ hΓ₁c x) (δ := δU) (κ := x + Real.sqrt N * D) (m := x + 1) (δ' := δU / 2)
    (θ₀ := δU / 4) (ε := Real.sqrt N * εE) hδU
    (by positivity) hγf (by linarith) (by positivity) (by linarith)
    (by positivity) hc1 hrowK hrowE hdecay hreal hpos hpert (FSqG hG Sq Γs x) (Ashift hG Γ₁ x) hFl hFr hAk hE
    (by linarith [hsmE]) ⟨SmallFieldBlocks.bc S.toDomSeq 0, SFBounds.bc_mem_detB S 0⟩
  rw [hsB] at h1 h2 h3 h4
  refine ⟨Γ, h1, h2, h3, h4, fun c c' Z => ?_, fun f => ?_⟩
  · by_cases hc : c ∈ Sq
    · by_cases hc' : c' ∈ Sq
      · have hk : c ∈ sBonds s := hsB ▸ hc
        have hk' : c' ∈ sBonds s := hsB ▸ hc'
        have h := h5 (sElem s hk) (sElem s hk') Z
        rw [hdist (sElem s hk).1 (sElem s hk').1] at h
        exact h
      · rw [entry_zero_of_not_mem h3 hc', norm_zero]
        positivity
    · have e : entry Γ c c' Z = 0 := by
        unfold entry
        exact apply_zero_of_not_mem h4 hc _
      rw [e, norm_zero]
      positivity
  · have h := hposF f
    rw [sum_s_eq s (fun c => hs2 (f c)), sum_s_eq s (fun c => ntr ((f c).conjTranspose * FSqG hG Sq Γs x f c)),
      hsB] at h
    convert h using 3 <;> (ext c; simp only [Finset.mem_filter])

end WalkFamilies
end CoreLean

end
