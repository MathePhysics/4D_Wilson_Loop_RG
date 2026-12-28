module

public import CoreLean.RemVQuadDef
public import CoreLean.RemCubeTermLocal
public import CoreLean.RemVZero
public import CoreLean.RemUnions
public import CoreLean.RemBallCells
public import CoreLean.LAV3

@[expose] public section

/-! # `prop:localised-action`(v): the functions `𝐕_g`, `𝐕_J` vanish at the unions which do not meet `𝒪`

BALABAN_CORE.tex, proof of `prop:localised-action`(v): "the first two terms vanish unless `Y` meets `𝒪`". With the
unions `Y_y`, `Y_r` of `lem:remainder-local` (`yUnion`, `rUnion`):
* the union of a block `y ∈ Γ_{n+1}` carries its point, which lies in `Ω_{n+1}`; the union of a bond of `𝖼(𝒪)` or of
  `𝖻(𝒪)` carries the initial point of a bond of `𝖻(𝒪)` (the central bond, `central_mem_bO`), so it meets `𝒪`
  (`meet_of_bO`). So no gauge-fixing term and no Jacobian term has a union `Y` which does not meet `𝒪`;
* a cube term with its centre `Y_c(□) ⊂ Y` and its parameter cubes in `Y`: the rows of the data vanish on its region
  (`rowsQ_fromBO`, `meet_of_bO`), so the two fields of `cubeFQ` agree on `Y_c(□)` by `prop:parameter-field`(iv)
  (`cubeFQ_eq_zero_of_rows`) and the term is that of the zero function (`cubeTQ_eq_zero_far`); this holds at every `A`
  at which the data are small, hence near `0`, so the Taylor polynomial removed from it vanishes as well.
Hence `VgQ_eq_zero_far`, `VJQ_eq_zero_far`. The functions of (i), formed with the cube functions `F` of the background,
`gaugeY` and `jacR`, are these at the background quadruple near `A = 0` (`Vg_eq_VgQ_bg`, `VJ_eq_VJQ_bg`, the argument
of `remainder_local_iQ` for one union).
* `Vg_eq_zero_of`, `cubeFQ_eq_zero_of_rows`, `cubeTQ_eq_zero_far`, `VgQ_eq_zero_far`, `VJQ_eq_zero_far`,
  `Vg_eq_VgQ_bg`, `VJ_eq_VJQ_bg`. -/

open scoped Classical Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

/-- **`𝐕_g(Y)` vanishes** if no point has the union `Y` and every cube term with its centre in `Y` vanishes near `0`
and at `A`. -/
theorem Vg_eq_zero_of {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F] {α κ π : Type*}
    [DecidableEq α] (g : ℂ) (K : Finset κ) (Yc : κ → Finset α) (t : κ → Finset α → (ι → F) → ℂ) (Py : Finset π)
    (Yy : π → Finset α) (Gy : π → (ι → F) → ℂ) (Y : Finset α) (A : ι → F)
    (ht : ∀ k ∈ K, Yc k ⊆ Y → t k (Y \ Yc k) =ᶠ[𝓝 0] 0 ∧ t k (Y \ Yc k) A = 0)
    (hy : ∀ y ∈ Py, Yy y ≠ Y) :
    Vg g K Yc t Py Yy Gy Y A = 0 := by
  unfold Vg
  rw [Finset.filter_eq_empty_iff.2 hy, Finset.sum_empty, add_zero]
  have h0 : ∀ k ∈ K.filter (fun k => Yc k ⊆ Y), t k (Y \ Yc k) A - T2 (t k (Y \ Yc k)) A = 0 := fun k hk => by
    obtain ⟨hkK, hkY⟩ := Finset.mem_filter.1 hk
    rw [(ht k hkK hkY).2, T2_congr_nhds (ht k hkK hkY).1]
    simp [T2]
  rw [Finset.sum_eq_zero h0, mul_zero]

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The cube function of a lift vanishes when the rows of the data vanish on its region** (see the module
documentation). -/
theorem cubeFQ_eq_zero_of_rows {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
    {KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ωT : IT → RWalk hD RW}
    {KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {κp β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ a₃ a₅ : ℝ} (hG : G.LieInput)
    (hPF : ∀ Yc, PFConclusions hG S.mM n Yc κp β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (k : Fin 4 → Fin (StepCubes.stepQ (oldSeq S n) n)) (σ' : Finset (stepSigma0 S n mw hmw' hC hmn k))
    (hσ' : ((finT σ' : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))) ⊆
      paramCubes (S := TT) S.mM n (stepYc S n mw hmw' hC k))
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (U : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))
    (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      (YSigma (S := TT) S.mM n (stepYc S n mw hmw' hC k) (finT σ' : Set (Tor (ellT (TT).L (TT).mT))))
      (Quad.move U v))
    (A : Form1 N (nn (hS S) S.mT S.k n))
    (h𝔟 : Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ'))
      (fun _ => 1) (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ'))
        (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    (hfar : ∀ c, c.val.1.2.1 ∈ (stepYc S n mw hmw' hC k ∪ ⋃ c ∈ (finT σ' : Set (Tor (ellT (TT).L (TT).mT))),
        cell (piSide (S := TT) S.mM n) c) →
      rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ'))
        (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A) c = 0)
    (s : stepSigma0 S n mw hmw' hC hmn k → ℂ) (hs : ∀ i, ‖s i‖ < Real.exp κp) :
    cubeFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g (Quad.move U v) A s = 0 := by
  set Z := ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ') with hZd
  set C : Set (Tor (ellT (TT).L (TT).mT)) := stepYc S n mw hmw' hC k ∪
    ⋃ c ∈ (finT σ' : Set (Tor (ellT (TT).L (TT).mT))), cell (piSide (S := TT) S.mM n) c with hCd
  have hYC : YSigma (S := TT) S.mM n (stepYc S n mw hmw' hC k) (finT σ' : Set (Tor (ellT (TT).L (TT).mT))) =
      (TT).ef ⁻¹' C := rfl
  have ht : ∀ c, ‖restrLift σ' s c‖ < Real.exp κp := fun c => hs _
  obtain ⟨-, -, -, hiv, -⟩ := hPF (stepYc S n mw hmw' hC k) (finT σ') hσ' U (restrLift σ' s) v hv hskew hadm ht
  have hsplit : SplitBy (hD := hD) (RW := RW)
      (YSigma (S := TT) S.mM n (stepYc S n mw hmw' hC k) (finT σ' : Set (Tor (ellT (TT).L (TT).mT))))
      ((TT).ef ⁻¹' C) := fun q _ r _ hq => Or.inl (hYC ▸ hq)
  have h0L : ∀ c, rowsOf Z (0 : LBond (TT) → Mat) c ∈ G.lieC := fun _ => (G.lieCSubmodule hG).zero_mem
  have hc₁₂ : 0 ≤ c₁₂ := by
    have h2 := retainedTripleSetLayerNorm_nonneg (S := TT) Z (fun _ => 1) (fun _ => zero_le_one)
      (rowsOf Z (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A))
    exact (mul_nonneg (Real.exp_pos _).le h2).trans h𝔟
  have h0s : Real.exp (112 * κp) * retainedTripleSetLayerNorm Z (fun _ => 1) (rowsOf Z (0 : LBond (TT) → Mat)) ≤
      c₁₂ := by
    have h : retainedTripleSetLayerNorm Z (fun _ => 1) (rowsOf Z (0 : LBond (TT) → Mat)) ≤ 0 :=
      (retainedTripleSetLayerNorm_le (S := TT) _ _ _ le_rfl).2 fun c => by simp [rowsOf]
    have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (112 * κp)).le
    linarith only [h', hc₁₂]
  have hrow : rowP Z C (rowsOf Z (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) =
      rowP Z C (rowsOf Z (0 : LBond (TT) → Mat)) := by
    funext c
    unfold rowP
    split_ifs with h
    · rw [hfar c h]
      simp [rowsOf]
    · rfl
  have hEq : (Quad.move U v).EqOn (Quad.move U v)
      (YSigma (S := TT) S.mM n (stepYc S n mw hmw' hC k) (finT σ' : Set (Tor (ellT (TT).L (TT).mT)))) :=
    ⟨fun _ _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ => rfl⟩
  have e𝔟 := hiv C U (restrLift σ' s) v hv hskew hadm ht hsplit hEq (fun _ _ _ => rfl)
    (rowsOf Z (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) (rowsOf Z (0 : LBond (TT) → Mat))
    (fun c => rowsProj_mem hG _ _) h0L h𝔟 h0s hrow
  -- `Y_c(□) ⊂ Y(σ')`
  have hCk : (⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k, cell (StepCubes.stepSide (oldSeq S n) n) c) ⊆ C := by
    intro x hx
    left
    show x ∈ ⋃ c ∈ (stepCellsW S n mw hmw' hC k : Set (Tor (ellT (TT).L (TT).mT))),
      cell (piSide (S := TT) S.mM n) c
    rw [piSide_walk S n mw hmw' hC]
    exact hx
  unfold cubeFQ
  have hF : formP (⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k, cell (StepCubes.stepSide (oldSeq S n) n) c)
        (paramField hG S.mM n (stepYc S n mw hmw' hC k) (finT σ') ωH KH ω0 K0 ωT KT a₃ a₅
          (extendParam (finT σ') (restrLift σ' s)) (Quad.move U v)
          (rowsOf Z (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A))).val =
      formP (⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k, cell (StepCubes.stepSide (oldSeq S n) n) c)
        (paramField hG S.mM n (stepYc S n mw hmw' hC k) (finT σ') ωH KH ω0 K0 ωT KT a₃ a₅
          (extendParam (finT σ') (restrLift σ' s)) (Quad.move U v) (rowsOf Z (0 : LBond (TT) → Mat))).val := by
    funext μ x
    by_cases hx : (oldSeq S n).ef x ∈
        ⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k, cell (StepCubes.stepSide (oldSeq S n) n) c
    · have h1 := congrFun (congrFun e𝔟 μ) x
      have hxC : (TT).ef x ∈ C := hCk hx
      simp only [formP, hxC, ↓reduceIte] at h1
      simp only [formP, hx, ↓reduceIte]
      exact h1.symm
    · simp only [formP, hx, ↓reduceIte]
  rw [hF, sub_self]

/-- **A cube term with its centre and its parameter cubes in a union `Y` which does not meet `𝒪` vanishes** (see the
module documentation). -/
theorem cubeTQ_eq_zero_far {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
    {KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ωT : IT → RWalk hD RW}
    {KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {a₃ a₅ κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ} (hG : G.LieInput)
    (hPF : ∀ Yc, PFConclusions hG S.mM n Yc κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hmn : S.mM + n ≤ (TT).mT + (TT).k) (hn1 : n + 1 ≤ S.k) (hκ : 0 < κ₁)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (hcb : ∀ c ∈ cset, cb (hS S) S.mT S.k n c ∈ bset) (rM g : ℝ)
    (U : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT)))
    (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ
      (Quad.move U v))
    (A : Form1 N (nn (hS S) S.mT S.k n))
    (h𝔟s : ∀ (Yc : Set (Tor (ellT (TT).L (TT).mT))) (σ : Finset (Tor (ellT (TT).L (TT).mT))),
      Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n Yc σ) (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n Yc σ) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    (Y : Finset (Tor (ellT (TT).L (TT).mT)))
    (hfarB : ∀ μ z, levelPoint S n z ∈ ⋃ c ∈ (Y : Set (Tor (ellT (TT).L (TT).mT))), cell (piSide (S := TT) S.mM n) c →
      (μ, z) ∉ bset)
    (k : Fin 4 → Fin (StepCubes.stepQ (oldSeq S n) n)) (hkY : stepCellsW S n mw hmw' hC k ⊆ Y)
    (σ : Finset (Tor (ellT (TT).L (TT).mT))) (hσY : σ ⊆ Y) :
    cubeTQ (stepSigma0 S n mw hmw' hC hmn k)
      (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := TT) S.mM n
        (stepCellsW S n mw hmw' hC k : Set (Tor (ellT (TT).L (TT).mT)))
        (finT τ : Set (Tor (ellT (TT).L (TT).mT))))
      (Finset.univ : Finset (stepSigma0 S n mw hmw' hC hmn k)).toList
      (fun σ' A => cubeFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g (Quad.move U v) A)
      σ A = 0 := by
  have hσ₀ : ((stepSigma0 S n mw hmw' hC hmn k : Finset (Tor (ellT (TT).L (TT).mT))) :
      Set (Tor (ellT (TT).L (TT).mT))) ⊆ paramCubes (S := TT) S.mM n (stepYc S n mw hmw' hC k) := by
    intro c hc
    simpa only [stepSigma0, Finset.coe_filter, Set.Finite.mem_toFinset, paramCubes, Set.mem_ofPred_eq] using hc
  unfold cubeTQ liftT
  split_ifs with hcnd
  · set σ' := liftF (stepSigma0 S n mw hmw' hC hmn k) σ with hσd
    have hσ' : ((finT σ' : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))) ⊆
        paramCubes (S := TT) S.mM n (stepYc S n mw hmw' hC k) := fun c hc => hσ₀ (finT_sub σ' hc)
    have hadm' := hadm.mono (Set.subset_univ (YSigma (S := TT) S.mM n (stepYc S n mw hmw' hC k)
      (finT σ' : Set (Tor (ellT (TT).L (TT).mT)))))
    -- the rows vanish on the region of the term
    have hfar : ∀ c, c.val.1.2.1 ∈ (stepYc S n mw hmw' hC k ∪ ⋃ c ∈ (finT σ' : Set (Tor (ellT (TT).L (TT).mT))),
          cell (piSide (S := TT) S.mM n) c) →
        rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ'))
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A) c = 0 := by
      intro c hc
      by_contra hne
      obtain ⟨b, hb, hbc⟩ := rowsQ_fromB S n mw hmw' hC (by omega) hG cset bset hcb rM g (Quad.move U v) A c hne
      have hpt : c.val.1.2.1 = levelPoint S n b.2 := (congrArg (fun t => t.2.1) hbc).symm
      have hmem : levelPoint S n b.2 ∈ ⋃ c ∈ (Y : Set (Tor (ellT (TT).L (TT).mT))),
          cell (piSide (S := TT) S.mM n) c := by
        rw [← hpt]
        rcases hc with hc | hc
        · obtain ⟨d, hd, hcd⟩ := Set.mem_iUnion₂.1 hc
          exact Set.mem_iUnion₂.2 ⟨d, Finset.mem_coe.2 (hkY (Finset.mem_coe.1 hd)), hcd⟩
        · obtain ⟨d, hd, hcd⟩ := Set.mem_iUnion₂.1 hc
          exact Set.mem_iUnion₂.2 ⟨d, Finset.mem_coe.2 (hσY (GridMaps.finT_liftF_sub (Finset.mem_coe.1 hd))), hcd⟩
      exact hfarB b.1 b.2 hmem hb
    have h𝔟 := h𝔟s (stepYc S n mw hmw' hC k) (finT σ')
    exact (term_congr_on _ _ (Real.one_lt_exp_iff.2 hκ)
      (fun p hp => cubeFQ_analyticAt_s S n mw hmw' hC hD hG hPF hmn k σ' hσ' cset bset rM g U v hv hskew hadm' A h𝔟
        p hp)
      (fun p _ => analyticAt_const)
      (fun p hp _ => cubeFQ_eq_zero_of_rows S n mw hmw' hC hD hG hPF hmn k σ' hσ' cset bset rM g U v hv hskew hadm' A
        h𝔟 hfar p hp)).trans (term_zero _ _ _)
  · rfl

end RetainedUnit
end CoreLean
