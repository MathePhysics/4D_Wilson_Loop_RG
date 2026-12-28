module

public import CoreLean.WilsonLoop.Core.CreatedFieldGrid
public import CoreLean.WilsonLoop.Core.PairPotRep
public import CoreLean.WilsonLoop.Core.CreatedMeanMap

@[expose] public section

/-!
# The potentials `𝐕_𝐑` of the new terms at corresponding pairs

Core (`BALABAN_CORE.tex`), `cor:step-r-invariance`(ii): for two steps with a grid map which carries the terms of the operation, the potentials `𝐕_𝐑(Y; q, A)` and
`𝐕'_𝐑(τ(Y); τ_*q, τ_*A)` agree, whatever representatives of the two pairs are chosen.

* `StepMap.InputCorr`: the terms of the two operations correspond.
* `StepMap.GridNums`: the conditions on the numbers.
* `StepMap.exists_rep_push`: the transported representative, with the correspondence of the quadruples.
* `StepMap.createdPot_map`: the potentials.
-/

open Set
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField LatticePaths
  ActStep Contracted Contracted.Grid RetainedVariational GridMaps BlockFormDirichlet.LayerBump
open CoreLean.WilsonLoop (FinerIdx createdPot layerPot pairFn quadPair pairMove IsRealPair PairsCorr PairPotSetting PairTerm FormReads)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}
  {𝒞' : StepCouplings ρ 𝒢' α₀ α₁ E₀} {X : FluctStep 𝔫 𝒢 𝒞} {X' : FluctStep 𝔫 𝒢' 𝒞'}
  {𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀}
  {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx} {F : WalkNums} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  {O : StepObjs hG 𝔫.rM F 𝒢.step.lt_k X.hmw X.hC 𝒢.ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {O' : StepObjs hG 𝔫.rM F 𝒢'.step.lt_k X'.hmw X'.hC 𝒢'.ΩD 𝒢'.Q 𝒢'.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}

namespace StepMap

/-- **The terms of the two operations correspond** under the grid map: `(j, X) ↦ (j, τ(X))` maps the terms with `X̂^{∼3} ⊂ W` onto those with `X̂^{∼3} ⊂ τ(W)`, and
the values agree at corresponding pairs of the sets of the terms, for permuted directions at the real pairs. -/
structure InputCorr (m : StepMap X X' 𝒱 W) (I : X.CreatedInput O) (I' : X'.CreatedInput O') : Prop where
  t : I'.t = I.t
  mv : I'.m = I.m
  mem : ∀ i ∈ I.T, coarseSet 𝒢.S 𝒢.step.lt_k i.hat ⊆ W → i.map m.τ ∈ I'.T
  surj : ∀ i' ∈ I'.T, coarseSet 𝒢'.S 𝒢'.step.lt_k i'.hat ⊆ m.im W → ∃ i ∈ I.T, coarseSet 𝒢.S 𝒢.step.lt_k i.hat ⊆ W ∧ i.map m.τ = i'
  cov : ∀ i ∈ I.T, coarseSet 𝒢.S 𝒢.step.lt_k i.hat ⊆ W → ∀ q ∈ I.𝔇 i, ∀ q' ∈ I'.𝔇 (i.map m.τ), m.τ.σ = 1 ∨ IsRealPair G q →
    PairsCorr m.τ i.dom q q' → I'.f (i.map m.τ) q' = I.f i q

variable (X F γ C₁₉) in
/-- **The conditions on the numbers** under which representatives and walks are transported. -/
structure GridNums (hGc : IsClosed G.mats) (hP₀ : P₀.Good) : Prop where
  ϱ_le : 𝒢.Q.P.ϱ ≤ 𝒢.Q.layer.ϱb
  mc_le : 2 * (27 + 𝒢.S.L) * 𝒢.S.L ^ 𝒢.Q.mc ≤ 𝒢.S.L ^ 𝒢.S.mM
  radii : ∀ Br a₀ a₁ : ℝ, 1 ≤ Br → X.Radii Br a₀ a₁ → (𝒢.S.L : ℝ) ^ 2 * a₀ ≤ (rep_dev_lieC G hG hGc R₀ P₀ hP₀).choose ∧
    (𝒢.S.L : ℝ) * a₁ ≤ (rep_dev_lieC G hG hGc R₀ P₀ hP₀).choose
  RW_ge : 30 ≤ F.RW
  RWM : (20 + 2 * F.RW) * 𝒢.S.L * 𝒢.S.L ^ 𝔫.mw ≤ 𝒢.S.L ^ 𝒢.S.mM
  γ_nonneg : 0 ≤ γ
  ccube_le : F.ccube ≤ 1 / 256
  C₁₉_nonneg : 0 ≤ C₁₉

variable (m : StepMap X X' 𝒱 W) {I : X.CreatedInput O} {I' : X'.CreatedInput O'} {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hZ : Z ⊆ W)

/-- **The transported representative**: the pair `τ_*q` has a representative whose quadruple is the transport of that of `q` on `Z`, and corresponds to it on the
neighbourhood of `Z`. -/
theorem exists_rep_push {hGc : IsClosed G.mats} {hP₀ : P₀.Good} (H : GridNums X F γ C₁₉ hGc hP₀) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hh : 1 ≤ hS R₀) (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) {Br : ℝ} (hBr : 1 ≤ Br) {a₀ a₁ : ℝ} (hr : X.Radii Br a₀ a₁)
    {q : PairOn (N := N) 𝒢.S (X.gs Z)} {U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) N}
    {A' : XBonds 𝒢.S (X.gs Z) → Matrix (Fin N) (Fin N) ℂ} {K : Form2 N (SequenceAverages.N0 𝒢.S)} {ψ : Form0 N (SequenceAverages.N0 𝒢.S)}
    {p : Form1 N (SequenceAverages.N0 𝒢.S)} (h : 𝒢.StepRep Br hBr (X.gs Z) a₀ a₁ q U A' K ψ p) :
    ∃ (U₀ : SupportedConfig 𝒢'.S (RetainedSmallField.fineSet 𝒢'.S (X'.gs (m.im Z))) N) (A₀ : XBonds 𝒢'.S (X'.gs (m.im Z)) → Matrix (Fin N) (Fin N) ℂ)
      (K₀ : Form2 N (SequenceAverages.N0 𝒢'.S)) (ψ₀ : Form0 N (SequenceAverages.N0 𝒢'.S)) (p₀ : Form1 N (SequenceAverages.N0 𝒢'.S)),
      𝒢'.StepRep Br hBr (X'.gs (m.im Z)) a₀ a₁ (m.push hZ q) U₀ A₀ K₀ ψ₀ p₀ ∧
      (X'.repQ (m.push hZ q) U₀ K₀ ψ₀ p₀).EqOn ((m.D.restr hZ).W.τ.transportQuad (gfine 𝒢.S (n + 1) Z) (X.repQ q U K ψ p))
        ((m.D.restr hZ).W.τ.map '' gfine 𝒢.S (n + 1) Z) ∧
      ∀ D : StepGrid 𝒢 𝒢' O O' (X.gs Z) (X'.gs (m.im Z)), D.τ.σ = m.τ.σ → (∀ x ∈ RetainedSmallField.fineSet 𝒢.S (X.gs Z), D.τ.map x = m.τ.map x) →
        m.τ.σ = 1 ∨ X.NearGood Z q → ∀ Y : Finset (scaleGrid 𝒢.S n).Idx, coarseSet 𝒢.S 𝒢.step.lt_k Y ⊆ Z →
          D.W.QuadCorr (gset 𝒢.S n Y) (X.repQ q U K ψ p) (X'.repQ (m.push hZ q) U₀ K₀ ψ₀ p₀) := by
  obtain ⟨hc0, hc1⟩ := H.radii Br a₀ a₁ hBr hr
  exact ⟨_, _, _, _, _, m.rep_map hGc hconn hP₀ hh hPG H.ϱ_le H.mc_le hZ hBr hr.pos₀ hr.pos₁ hc0 hc1 h, m.quad_map hZ q (U, A') K ψ p,
    fun D hσ hmap hgood Y hY => m.quadCorr hZ D hσ hmap q (U, A') K ψ p hgood hY⟩

/-- **The potentials `𝐕_𝐑` at corresponding pairs** (`prop:r-potentials-pairs`(i), (iv)), for the domains `Y` with `Y^{∼3} ⊂ Z` and corresponding small fields. -/
theorem createdPot_map {hGc : IsClosed G.mats} {hP₀ : P₀.Good} (H : GridNums X F γ C₁₉ hGc hP₀) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hh : 1 ≤ hS R₀) (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) (hI : m.InputCorr I I') (hZc : (scaleGrid 𝒢.S (n + 1)).Conn Z)
    (hW : ∀ D : StepGrid 𝒢 𝒢' O O' (X.gs Z) (X'.gs (m.im Z)), D.WalksCorr I.cΓ) {m₁ m₂ : ℕ} {D₁ : Set (Fin m₁ → ℂ)} {D₂ : Set (Fin m₂ → ℂ)}
    (f : FluctStep.CreatedFam I Z m₁ D₁) (f' : FluctStep.CreatedFam I' (m.im Z) m₂ D₂) {z : Fin m₁ → ℂ} (hz : z ∈ D₁) {z' : Fin m₂ → ℂ} (hz' : z' ∈ D₂)
    (h : f'.q z' = m.push hZ (f.q z)) (hgood : m.τ.σ = 1 ∨ 𝒢.PairReal (f.q z) ∧ X.NearGood Z (f.q z))
    {Y : Finset (scaleGrid 𝒢.S n).Idx} (hY : (scaleGrid 𝒢.S n).Conn Y) (hYZ : coarseSet 𝒢.S 𝒢.step.lt_k Y ⊆ Z)
    {A : 𝒢.Fld} (hA : A ∈ SmallFd G (S₀ 𝒢.S n 𝒢.bs Y) (5 / 3 * I.t)) {A' : 𝒢'.Fld}
    (hA' : A' ∈ SmallFd G (S₀ 𝒢'.S n 𝒢'.bs (Y.image (m.D.φ n))) (5 / 3 * I.t)) (hAA : ∀ b b', (m.D.restr hZ).BRel b b' → A' b'.1 b'.2 = A b.1 b.2) :
    createdPot O' (X'.Ur f'.U) f'.coord 𝒞'.g (I'.on (m.im Z)) I'.f (I'.reads_on (m.im Z)) (m.im Z) (Y.image (m.D.φ n)) z' A' =
      createdPot O (X.Ur f.U) f.coord 𝒞.g (I.on Z) I.f (I.reads_on Z) Z Y z A := by
  have hZc' : (scaleGrid 𝒢'.S (n + 1)).Conn (m.im Z) := (m.im_conn hZ).2 hZc
  have hYs : Y ⊆ fineSet 𝒢.step.lt_k Z := subset_fineSet 𝒢.step.lt_k hYZ
  have hY' : (scaleGrid 𝒢'.S n).Conn (Y.image (m.D.φ n)) := ((m.D.restr hZ).isoN.conn_iff hYs).2 hY
  have hYZ' : coarseSet 𝒢'.S 𝒢'.step.lt_k (Y.image (m.D.φ n)) ⊆ m.im Z := (m.im_coarse hZ hYZ).subset.trans (Finset.image_subset_image hYZ)
  have hY3 : gset 𝒢.S n (WilsonLoop.Cubes.enlargeIter 3 Y) ⊆ X.gs Z := (WilsonLoop.gset_enlarge_subset 𝒢.step.lt_k Y).trans (gset_mono hYZ)
  have hYsub : gset 𝒢.S n Y ⊆ X.gs Z := (gset_mono (WilsonLoop.Cubes.subset_enlargeIter 3 Y)).trans hY3
  have hYsub' : gset 𝒢'.S n (Y.image (m.D.φ n)) ⊆ X'.gs (m.im Z) :=
    (gset_mono (WilsonLoop.Cubes.subset_enlargeIter 3 _)).trans ((WilsonLoop.gset_enlarge_subset 𝒢'.step.lt_k _).trans (gset_mono hYZ'))
  have hA't : A' ∈ SmallFd G (S₀ 𝒢'.S n 𝒢'.bs (Y.image (m.D.φ n))) (5 / 3 * I'.t) := by rw [hI.t]; exact hA'
  -- the representatives
  have r := f.rep z hz
  have r' := f'.rep z' hz'
  obtain ⟨U₀, A₀, K₀, ψ₀, p₀, r₀, -, hQ₀⟩ := m.exists_rep_push (O' := O') hZ H hconn hh hPG f.hBr f.radii r
  have hr₀ := f.radii.other X'
  obtain ⟨D, hσ, hmap⟩ := exists_stepGrid 𝒢 𝒢' O O' (Z := X.gs Z) (Z' := X'.gs (m.im Z)) (m.D.restr hZ).τ (m.D.restr hZ).image_gfine
    (X.zcond (hZ.trans m.sub) hZc) (X'.zcond (m.im_sub hZ) hZc') H.RW_ge X.walks.2.1 H.RWM ((by norm_num : 28 ≤ 49).trans (𝒢.L_eq ▸ X.L49))
  replace hσ : D.τ.σ = m.τ.σ := hσ
  replace hmap : ∀ x ∈ RetainedSmallField.fineSet 𝒢.S (X.gs Z), D.τ.map x = m.τ.map x := hmap
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : QuadCoord hG (S := walkSeq 𝒢'.S n 𝔫.mw X'.hmw X'.hC), w₀ = X'.repW (m.push hZ (f.q z)) U₀ A₀ K₀ ψ₀ p₀ := ⟨_, rfl⟩
  have e₀ : pt (T := walkSeq 𝒢'.S n 𝔫.mw X'.hmw X'.hC) hG (X'.Ur U₀) w₀ = X'.repQ (m.push hZ (f.q z)) U₀ K₀ ψ₀ p₀ := by rw [hw₀]; exact X'.pt_repW r₀
  have e₁ : pt (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) hG (X.Ur f.U) (f.coord z) = f.quad z := f.pt_coord hz
  have e₂ : pt (T := walkSeq 𝒢'.S n 𝔫.mw X'.hmw X'.hC) hG (X'.Ur f'.U) (f'.coord z') = f'.quad z' := f'.pt_coord hz'
  have hQ : D.W.QuadCorr (gset 𝒢.S n Y) (pt (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) hG (X.Ur f.U) (f.coord z))
      (pt (T := walkSeq 𝒢'.S n 𝔫.mw X'.hmw X'.hC) hG (X'.Ur U₀) w₀) := by rw [e₀, e₁]; exact hQ₀ D hσ hmap (hgood.imp_right (·.2)) Y hYZ
  -- the hypotheses at the transported representative
  have s := f.setting.setting z hz Y hY hYZ A hA
  have s' := f'.setting.setting z' hz' (Y.image (m.D.φ n)) hY' hYZ' A' hA't
  have hU : (pt (T := walkSeq 𝒢'.S n 𝔫.mw X'.hmw X'.hC) hG (X'.Ur U₀) w₀).U = (pt (T := walkSeq 𝒢'.S n 𝔫.mw X'.hmw X'.hC) hG (X'.Ur f'.U) (f'.coord z')).U := by
    rw [e₀, e₂]; exact (congrArg (pairConfig 𝒢'.S) h).symm
  have hJ : ∀ μ x, IsInteriorBond 𝒢'.S (RetainedSmallField.fineSet 𝒢'.S (X'.gs (m.im Z))) μ x →
      (pt (T := walkSeq 𝒢'.S n 𝔫.mw X'.hmw X'.hC) hG (X'.Ur U₀) w₀).J μ x =
        (pt (T := walkSeq 𝒢'.S n 𝔫.mw X'.hmw X'.hC) hG (X'.Ur f'.U) (f'.coord z')).J μ x := fun μ x hx => by
    rw [e₀, e₂]
    exact (X'.J_rep r₀ hx).trans ((congrArg (fun q : PairOn (N := N) 𝒢'.S (X'.gs (m.im Z)) => formValue 𝒢'.S (X'.gs (m.im Z)) q.2 μ x) h).symm.trans
      (X'.J_rep r' hx).symm)
  have hJT : ∀ i ∈ I'.on (m.im Z), ∀ μ x, IsInteriorBond 𝒢'.S (RetainedSmallField.fineSet 𝒢'.S i.dom) μ x →
      (pt (T := walkSeq 𝒢'.S n 𝔫.mw X'.hmw X'.hC) hG (X'.Ur U₀) w₀).J μ x =
        (pt (T := walkSeq 𝒢'.S n 𝔫.mw X'.hmw X'.hC) hG (X'.Ur f'.U) (f'.coord z')).J μ x := fun i hi μ x hx =>
    hJ μ x (isInteriorBond_mono (fun y hy => i.dom_subset_coarse (FluctStep.CreatedInput.mem_on.1 hi).2 hy) hx)
  have hsk : ∀ μ ν x, (liftQ hG w₀).2.1 μ ν x = -(liftQ hG w₀).2.1 ν μ x := fun μ ν x => by
    have h1 := (X'.ok_rep r₀).2 ν μ x
    rw [← e₀] at h1; exact h1
  have hadm := I'.adm (m.im_sub hZ) hr₀ r₀ _ hYZ'
  rw [← e₀] at hadm
  have s₀ := s'.of_samePair (U₂ := X'.Ur U₀) (v₂ := liftQ hG w₀) hU hJT (WilsonLoop.lieCQuad_liftQ hG w₀) hsk
    (admissible_QXT_of_QGamXT G I'.cΓ_le F.cE_le hadm) (I'.nums _ _ A' hA't.2.2)
  have k₂ : VOk G (pt (T := walkSeq 𝒢'.S n 𝔫.mw X'.hmw X'.hC) hG (X'.Ur f'.U) (f'.coord z')) := by rw [e₂]; exact X'.ok_rep r'
  have p₁ := s'.pairPot_samePair s₀ I'.κp_pos ((by norm_num : 3 ≤ 4).trans X'.walks.2.1) X'.lieC k₂
    (by have h1 := X'.ok_rep r₀; rw [← e₀] at h1; exact h1) hU (fun μ x hx => hJ μ x (isInteriorBond_mono (fun y hy => hYsub' hy) hx)) hJT
    (f'.rows_le z' hz' _ hY' hYZ' A' hA't)
  -- the cubes and the field under the extended map
  have eY : Y.image (m.D.φ n) = Y.image (cubeφ D.τ n) := (m.image_ext hmap hYsub).symm
  have eA : A' = D.W.transportNL A := m.field_ext hZ D hσ hmap hYZ hYZ' hA hA' hAA
  have s₁ : PairPotSetting (S := 𝒢'.S) O' (X'.Ur U₀) (liftQ hG w₀) 𝒞.g (D.W.transportNL A) (f'.V z') (f'.B₁ z') I'.α (I'.on (m.im Z)) (f'.P z') I'.𝔇 I'.f I'.m κ
      I'.Bb I'.η I'.cζ I'.ϱ (Y.image (cubeφ D.τ n)) := by rw [← eY, ← eA, ← m.g_eq]; exact s₀
  have hT : ∀ i ∈ I.on Z, i.hat ⊆ Y → i.map D.τ ∈ I'.on (m.im Z) := fun i hi hiY => by
    obtain ⟨h1, h2⟩ := FluctStep.CreatedInput.mem_on.1 hi
    rw [m.finerMap_ext hmap h2]
    refine FluctStep.CreatedInput.mem_on.2 ⟨hI.mem i h1 (h2.trans hZ), ?_⟩
    rw [m.finerMap_hat (h2.trans hZ), m.im_coarse hZ h2]
    exact Finset.image_subset_image h2
  have hsurj : ∀ i' ∈ I'.on (m.im Z), i'.hat ⊆ Y.image (cubeφ D.τ n) → ∃ i ∈ I.on Z, i.hat ⊆ Y ∧ i.map D.τ = i' := fun i' hi' hiY' => by
    obtain ⟨h1, h2⟩ := FluctStep.CreatedInput.mem_on.1 hi'
    obtain ⟨i, h3, h4, rfl⟩ := hI.surj i' h1 (h2.trans (Finset.image_subset_image hZ))
    rw [← eY, m.finerMap_hat h4] at hiY'
    have h5 : i.hat ⊆ Y := fun c hc => by
      obtain ⟨d, hd, e⟩ := Finset.mem_image.1 (hiY' (Finset.mem_image_of_mem _ hc))
      have h6 := m.D.isoN.li c (subset_fineSet 𝒢.step.lt_k h4 hc)
      have h7 := m.D.isoN.li d (subset_fineSet 𝒢.step.lt_k (hYZ.trans hZ) hd)
      rw [← h6, ← e, h7]; exact hd
    have h6 := (coarseSet_mono (hj := 𝒢.step.lt_k) h5).trans hYZ
    exact ⟨i, FluctStep.CreatedInput.mem_on.2 ⟨h3, h6⟩, h5, m.finerMap_ext hmap h6⟩
  have hadm₁ := I.adm (hZ.trans m.sub) f.radii r Y hYZ
  rw [show X.repQ (f.q z) f.U (f.K z) (f.ψ z) (f.p z) = _ from e₁.symm] at hadm₁
  have p₂ := D.pairPot_transport (hW D) (X.zcond (hZ.trans m.sub) hZc) 𝒢.step.sep 𝒢'.step.sep H.γ_nonneg H.ccube_le I.κp_pos H.C₁₉_nonneg
    (Nat.add_le_add 𝒢.S.mM_le 𝒢.step.lt_k.le) (Nat.add_le_add 𝒢'.S.mM_le 𝒢'.step.lt_k.le) hY3 (m.yRegion hZ D hmap hZc hY hYZ hY' hYZ') hQ hadm₁ s s₁ hT hsurj
    fun i hi hiY H₁ hH t ht hb t' ht' hb' => by
      obtain ⟨h1, h2⟩ := FluctStep.CreatedInput.mem_on.1 hi
      have hdom : RetainedSmallField.fineSet 𝒢.S i.dom ⊆ RetainedSmallField.fineSet 𝒢.S (X.gs Z) := fun x hx => i.dom_subset_coarse h2 hx
      have T' := s₁.term (i.map D.τ) (hT i hi hiY)
      rw [hI.mv] at T' ht'
      refine D.pairTerm_map (fun x hx => sub_nearZ _ _ _ (hY3 (gset_mono (i.natural_subset_enlarge hiY) hx)))
        (fun x hx w hw => ofs_mem_nearZ (hdom hx) hw) hQ s.V_mem s₁.V_mem (s.term i hi) T' (fun q hq q' hq' hr hc => ?_) ?_ hH ht hb ht' hb'
      · have ei : (i.map D.τ : FinerIdx 𝒢'.step.lt_k.le) = i.map m.τ := m.finerMap_ext hmap h2
        rw [ei] at hq' ⊢
        refine hI.cov i h1 (h2.trans hZ) q hq q' hq' (hr.imp_left hσ.symm.trans) ⟨fun μ x hx => ?_, fun μ x hx => ?_⟩
        · have h3 := hc.1 μ x hx
          rwa [hσ, hmap x (hdom hx.1)] at h3
        · have h3 := hc.2 μ x hx
          rwa [hσ, hmap x (hdom hx.1.1)] at h3
      · rcases hgood with h3 | ⟨h3, -⟩
        · exact .inl ⟨hσ.trans h3, f.moved z hz i hi, fun H₂ h4 s₂ h5 => f'.moved z' hz' _ (hT i hi hiY) H₂ h4 s₂ (by rw [hI.mv]; exact h5)⟩
        · exact .inr ⟨f.real z hz h3 i hi, f'.real z' hz' (by rw [h]; exact m.push_real hZ h3) _ (hT i hi hiY)⟩
  have hcg : ∀ {g₁ g₂ : ℝ} {A₁ A₂ : 𝒢'.Fld} {Y₁ Y₂ : Finset (scaleGrid 𝒢'.S n).Idx} {q : Quad (walkSeq 𝒢'.S n 𝔫.mw X'.hmw X'.hC) N}
      {T : Finset (FinerIdx 𝒢'.step.lt_k.le)} {Φ : FinerIdx 𝒢'.step.lt_k.le → Form1 N (SequenceAverages.N0 𝒢'.S) → ℂ}
      (h₁ h₂ : ∀ i ∈ T, WilsonLoop.Cubes.IsConn i.2 ∧ FormReads i.dom (Φ i)), g₁ = g₂ → A₁ = A₂ → Y₁ = Y₂ →
        layerPot O' q g₁ A₁ T Φ h₁ Y₁ = layerPot O' q g₂ A₂ T Φ h₂ Y₂ := by
    rintro _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl; rfl
  unfold createdPot
  rw [ite_eq_left hYZ', ite_eq_left hYZ]
  exact p₁.symm.trans ((hcg _ _ m.g_eq eA eY).trans p₂)

end StepMap

end WalkFamilies
end CoreLean

end
