module

public import CoreLean.WilsonLoop.Core.StepArgSpace
public import CoreLean.WilsonLoop.Core.StepArgDomain
public import CoreLean.WilsonLoop.Core.StepPartsCast
public import CoreLean.WilsonLoop.Core.PairSpaceEquality

@[expose] public section

/-!
# The arguments of a step in the pair spaces of the density

Core, `lem:sets-in-spaces`, in the proof of `thm:step-density`: the regular terms of the next scale, which a new boundary term subtracts, are defined at the arguments of the
step. The arguments of a density live over the lattice of its cube system, and the representatives over that of a sequence of domains.

* `RepArgs.Represents.pair_fst`, `RepArgs.Represents.pair_snd`: the restriction of the pair to a set of the support, read on the bonds of the upstream space.
* `exists_restrict_mem_pairSpace`: the restriction lies in the space of `def:pair-space`.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators WalkLocal RetainedGauge RetainedUnit RetainedVariational RetainedSmallField WalkFamilies LatticePaths
  MovedPlaquette SpaceStability PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {i n : ℕ} [NeZero n] {e : n = SequenceAverages.N0 S}
  {Y : Finset (Site n)} {Y' W : Finset (Site (SequenceAverages.N0 S))} {hY : Y' = Y.image (Site.cast e)} {X : Finset (Site n)} {X' : Set (Tor (ellT S.L S.mT))}

omit [NeZero N] in
/-- The gauge field of the restricted pair is that of the representative. -/
theorem RepArgs.Represents.pair_fst {t : BdArgs N n i Y} {x : RepArgs N (SequenceAverages.N0 S) i} (hx : x.Represents G (aC S) W (BdArgs.cast e hY t)) (hXY : X ⊆ Y)
    (hX : RetainedSmallField.fineSet S X' = Site.cast e '' (X : Set (Site n))) (hXW : ∀ y ∈ RetainedSmallField.fineSet S X', y ∈ Y' ∩ W) (b : XBonds S X') :
    (pairOnEquiv hX (t.1.restrict hXY)).1 b = expU ((Complex.I * aC S) • x.A b.val.1 b.val.2) * x.U b.val.1 b.val.2 := by
  have hb : (b.val : Fin 4 × Site (SequenceAverages.N0 S)) ∈ bondsIn (Y' ∩ W) := mem_bondsIn.2 ⟨hXW _ b.2.1, hXW _ b.2.2⟩
  rw [mul_smul]
  exact hx.eq_U ⟨b.val, bondsIn_mono Finset.inter_subset_left hb⟩ hb

omit [NeZero N] in
/-- At the interior bonds the second entry of the restricted pair is that of the representative. -/
theorem RepArgs.Represents.pair_snd {t : BdArgs N n i Y} {x : RepArgs N (SequenceAverages.N0 S) i} (hx : x.Represents G (aC S) W (BdArgs.cast e hY t)) (hXY : X ⊆ Y)
    (hX : RetainedSmallField.fineSet S X' = Site.cast e '' (X : Set (Site n))) (hXW : ∀ y ∈ RetainedSmallField.fineSet S X', y ∈ Y' ∩ W) (b : XBonds S X')
    (hi : IsInteriorBond S (RetainedSmallField.fineSet S X') b.val.1 b.val.2) :
    (pairOnEquiv hX (t.1.restrict hXY)).2 b = (Ds2 (aC S) x.U x.K + D0 (aC S) x.U x.ψ + x.p) b.val.1 b.val.2 := by
  have hb : (b.val : Fin 4 × Site (SequenceAverages.N0 S)) ∈ bondsIn (Y' ∩ W) := mem_bondsIn.2 ⟨hXW _ b.2.1, hXW _ b.2.2⟩
  exact hx.eq_J ⟨b.val, bondsIn_mono Finset.inter_subset_left hb⟩ hb
    (RepArgs.mem_innerBondsIn_of_isInteriorBond (WalkFamilies.isInteriorBond_mono (fun y hy => Finset.mem_coe.2 (hXW y hy)) hi))

/-- **`lem:sets-in-spaces` for the arguments of a step**: the restriction of the pair to a union `X` of cubes in the last layer lies in the space of `def:pair-space` of the
scale `j`, if the bounds of the step hold on a margin about `X` and `X` lies in the support `W` of the step. -/
theorem exists_restrict_mem_pairSpace (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) {R₀ : SeqDom} (hR₀ : 28 ≤ R₀.L)
    {P₀ : DerivedConstants hG R₀.L} (hP₀ : P₀.Good) {m₁ R₁ : ℕ} (hSize : 2 ≤ R₁ * R₀.L ^ m₁) (hBox : RetainedBoxGaugeTheorem hG R₀.L m₁ R₁) {h : ℕ} (hLh : R₀.L = 2 * h + 1) (hh : 1 ≤ h)
    (hpg : PairGridGood G hG hGc hconn h hh P₀) :
    ∃ c₅ cdl Crm cα : ℝ, 0 < c₅ ∧ 0 < cdl ∧ 0 < Crm ∧ 0 < cα ∧
      ∀ {C' : CubeSystem} (P : PairSpaceParams N C' G) {he : C'.eM ≤ C'.mT} {R : ℕ} [NeZero R] (D : DomainSeq C'.toScales C'.eM he R),
      C'.L = R₀.L → P.setting.pair.P.SameNumbers P₀ →
      P.setting.pair.P.ϱ ≤ P.setting.pair.layer.ϱb → 27 ≤ D.toSeqDom.R → 2 * (27 + C'.L) * C'.L ^ P.setting.pair.mc ≤ C'.L ^ C'.eM → m₁ ≤ C'.eM →
      C'.L * (R₁ * C'.L ^ m₁) ≤ C'.L ^ C'.eM → ∀ {j : ℕ}, j ≤ D.toSeqDom.k → (∀ l, j < l → D.toSeqDom.Ω l = ∅) → 4 * (C'.L ^ j + 2) < SequenceAverages.N0 D.toSeqDom →
      ∀ {X Y : Finset (Site C'.size)} (hXY : X ⊆ Y) {Y' W : Finset (Site (SequenceAverages.N0 D.toSeqDom))} (hY : Y' = Y.image (Site.cast D.size_eq_N0))
        {Yt Ys : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))}, C'.toTorus X ⊆ D.toSeqDom.Ω j → X.image (Site.cast D.size_eq_N0) ⊆ W →
        extSet D.toSeqDom (C'.toTorus X) ((R₁ * D.toSeqDom.L ^ m₁ : ℕ) * sp D.toSeqDom.L D.toSeqDom.k j) ⊆ Yt → C'.toTorus X ⊆ Ys →
      ∀ {t n' γ₀ : ℝ}, 0 < t → 0 < n' → 0 ≤ γ₀ → 20 * (C'.L : ℝ) ^ 4 * (C'.L : ℝ) ^ C'.eM * t ≤ c₅ → (C'.L : ℝ) ^ C'.eM * (t + n') ≤ cdl → Real.sqrt N * t ≤ 1 / 512 →
      n' ≤ 1 / 512 → ∀ {α₀ α₁ γ₀' rG : ℝ}, Crm * (t + n') ≤ α₀ → n' ≤ α₁ → γ₀ ≤ γ₀' → (C'.L : ℝ) ^ 2 * α₀ ≤ cα → (C'.L : ℝ) * α₁ ≤ cα → G.IsLogRadius rG →
        Real.exp (20 * C'.L * C'.M * P.Br * α₀) - 1 ≤ rG →
      ∀ {i : ℕ} {B : ℝ} {Bo : Fin i → Set (Fin 4 × Site (SequenceAverages.N0 D.toSeqDom))} {δ : Fin i → ℝ} {𝒟 : Set (RepArgs N (SequenceAverages.N0 D.toSeqDom) i)}
        {s : BdArgs N C'.size i Y}, BdArgs.cast D.size_eq_N0 hY s ∈ stepDat hG D.toSeqDom W Yt Ys P.setting.pair.βd t n' γ₀ B Bo δ 𝒟 →
        s.1.restrict hXY ∈ WilsonLoop.pairSpace P j X α₀ α₁ γ₀' := by
  obtain ⟨c₅, cdl, Crm, h1, h2, h3, hmem⟩ := exists_stepArg_pairSpace (hG := hG) hGc hconn hR₀ hP₀ hSize hBox
  obtain ⟨cα, h7, hup⟩ := exists_mem_pairSpace_of_upstream G hG hGc hconn R₀ P₀ hP₀ hLh hh hpg
  refine ⟨c₅, cdl, Crm, cα, h1, h2, h3, h7, ?_⟩
  intro C' P he R _ D hL hsame hϱ h27 hM hm₁ hRM j hjk hemp hN X Y hXY Y' W hY Yt Ys hXj hXW hYt hYs t n' γ₀ ht hn' hγ₀ n1 n2 n3 n4 α₀ α₁ γ₀' rG a1 a2 a3 a4 a5 hrG a6
    i B Bo δ 𝒟 s hs
  obtain ⟨hJ, x, hx, hst, -⟩ := hs
  have hX := D.ef_preimage_toTorus X
  have hXW' : ∀ y ∈ RetainedSmallField.fineSet D.toSeqDom (C'.toTorus X), y ∈ Y' ∩ W := fun y hy => by
    have hy' : y ∈ X.image (Site.cast D.size_eq_N0) := by
      rw [← Finset.mem_coe, Finset.coe_image]
      exact hX ▸ hy
    exact Finset.mem_inter.2 ⟨hY ▸ Finset.image_subset_image hXY hy', hXW hy'⟩
  have hα₀ : 0 ≤ α₀ := (mul_nonneg h3.le (add_nonneg ht.le hn'.le)).trans a1
  have key := hmem D.toSeqDom (P.setting.pair.transport D.toSeqDom rfl rfl P.setting.pair.mc_le) hL hsame hϱ h27 ((Nat.le_add_right _ 2).trans P.setting.pair.mc_add_two_le) hM hm₁ hRM hjk hemp hN hXj hYt hYs
    ht hn' hγ₀ n1 n2 n3 n4 hst hx.U_mem hx.A_mem hx.K_mem hx.ψ_mem hx.p_mem hx.skew (pairOnEquiv hX (s.1.restrict hXY)) (hx.pair_fst hXY hX hXW')
    (fun b => hJ ⟨b.val, bondsIn_mono Finset.inter_subset_left (mem_bondsIn.2 ⟨hXW' _ b.2.1, hXW' _ b.2.2⟩)⟩) (hx.pair_snd hXY hX hXW') α₀ α₁ γ₀' a1 a2 a3
  have k := hup P D hL hsame hM hα₀ (hn'.trans_le a2) a4 a5 hrG a6 _ ⟨_, _, key⟩
  rwa [Equiv.symm_apply_apply] at k

end CoreLean.WilsonLoop

end
