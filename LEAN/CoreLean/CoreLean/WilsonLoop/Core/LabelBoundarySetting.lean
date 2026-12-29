module

public import CoreLean.WilsonLoop.Core.LabelBlocks

/-!
# The boundary terms of a label in the proposition on their potentials

`prop:boundary-potentials` (Core, `BALABAN_CORE.tex`) for the terms of a label: the geometric hypotheses of `BoundarySetting` follow from
`lem:boundary-geometry`.

* `Label.TermData`: a term `(j, X)` of a label with its width, its range, and its function `Φ_τ`, which reads the form on the blocks
  `X_τ`; `TermData.toTerm`: the term with links, with the numbers `i(τ)`.
* `Label.TermData.near`: the near terms.
* `Label.boundarySetting`: the hypotheses of the proposition.
-/

@[expose] public section

open Finset
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators
open Cubes Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {R₀ : ℕ} [NeZero R₀]

namespace Label

/-- **A boundary term of a label** for a step: the pair `(j, X)` with `X ∈ 𝐃_j`, which contains a site near `Z_j`, the width, the range,
and the function of the move, which reads the form on the bonds of the blocks which meet the part `X^♮ ∩ W` of the support in the support `W` of the label (`def:label`). -/
structure TermData (N : ℕ) (D : DomainSeq C.toScales C.eM C.eM_le_mT R₀) (ℓ : Label C n) (hn : n + 1 ≤ C.k) where
  scale : Fin (n + 1)
  X : Finset (C.pi scale ((Nat.lt_succ_iff.1 scale.2).trans (Nat.le_of_succ_le hn))).Idx
  w : ℕ
  r : ℕ
  Φ : Form1 N (SequenceAverages.N0 D.toSeqDom) → ℂ
  isConn : IsConn X
  w_le : w ≤ 3
  r_le : r ≤ C.R scale / 8 + 4
  near_large : ∃ y ∈ (C.pi scale ((Nat.lt_succ_iff.1 scale.2).trans (Nat.le_of_succ_le hn))).unionSites X, ∃ z ∈ ℓ.Z scale,
    dinf y z ≤ 2 * (C.M * C.R scale * C.L ^ (scale : ℕ))
  reads : FormReads (S := D.toSeqDom) (C.toScales.toTorus (D.blockHull n (ℓ.boundarySupport scale _ w r X ∩ ℓ.support))) Φ

namespace TermData

variable {D : DomainSeq C.toScales C.eM C.eM_le_mT R₀} {ℓ : Label C n} {hn : n + 1 ≤ C.k}

/-- The support `X^♮`. -/
def supp (t : TermData N D ℓ hn) : Finset (Site C.size) := ℓ.boundarySupport t.scale _ t.w t.r t.X

/-- The set `X_τ` of the blocks which meet the support, in the support of the label. -/
def dom (t : TermData N D ℓ hn) : Finset (Site C.size) := D.blockHull n (t.supp ∩ ℓ.support)

theorem dom_subset (t : TermData N D ℓ hn) : t.dom ⊆ D.blockHull n t.supp := DomainSeq.blockHull_mono Finset.inter_subset_left

/-- The sites of `X_τ` which lie near `Z_n`. -/
def inner (t : TermData N D ℓ hn) : Finset (Site C.size) :=
  t.dom.filter fun x => ∃ y, (∃ z ∈ ℓ.Z n, dinf y z ≤ 3 * reach C n) ∧ dinf x y ≤ C.L ^ n

/-- **The near terms** (`lem:boundary-geometry`). -/
def near (t : TermData N D ℓ hn) : Prop := ℓ.IsNear t.supp

/-- The term with its links. -/
def toTerm (t : TermData N D ℓ hn) (hL : 15 ≤ C.L) (hR : 11 ≤ C.R (n + 1))
    (hΩ : DistGE (8 * (C.M * C.R (n + 1) * C.L ^ (n + 1))) (D.Ω (n + 1)) (ℓ.Z n)) :
    BoundaryTerm N D.toSeqDom n (Nat.le_of_succ_le hn) :=
  ℓ.boundaryTerm hn hL hR hΩ t.scale t.X t.isConn t.w_le t.r_le t.dom t.inner (Finset.filter_subset _ _)
    (fun _ hx => DomainSeq.cubeOf_eq_of_mem_blockHull (Nat.le_of_succ_le hn) (t.dom_subset hx)) (DomainSeq.topLayer_le (D := D) t.supp) t.Φ t.reads

/-- The sites of `X_τ` of a near term have a distance of at least `4MR_{n+1}a_{n+1} + 2a_n` from `Ω_{n+1}`. -/
theorem near_dist (t : TermData N D ℓ hn) (hΩ : DistGE (8 * reach C n) (D.Ω (n + 1)) (ℓ.Z n)) (ht : t.near) :
    ∀ x ∈ fineSet D.toSeqDom (C.toScales.toTorus t.dom), ∀ z ∈ D.toSeqDom.Ω (n + 1),
      ((4 * reach C n + 2 * C.L ^ n : ℕ) : ℝ) * eta C.L C.k ≤ dist (D.toSeqDom.ef x) z :=
  IsNear.dist_le hΩ ht fun _ hx => DomainSeq.dinf_le_of_mem_blockHull (t.dom_subset hx)

/-- The sites of the inner set have this distance for every term. -/
theorem inner_dist (t : TermData N D ℓ hn) (hΩ : DistGE (8 * reach C n) (D.Ω (n + 1)) (ℓ.Z n)) :
    ∀ x ∈ fineSet D.toSeqDom (C.toScales.toTorus t.inner), ∀ z ∈ D.toSeqDom.Ω (n + 1),
      ((4 * reach C n + 2 * C.L ^ n : ℕ) : ℝ) * eta C.L C.k ≤ dist (D.toSeqDom.ef x) z :=
  IsNear.dist_le (ℓ := ℓ) hΩ (A := Finset.univ.filter fun y => ∃ z ∈ ℓ.Z n, dinf y z ≤ 3 * reach C n)
    (fun _ hy => (Finset.mem_filter.1 hy).2) fun x hx => by
      obtain ⟨-, y, hy, hxy⟩ := Finset.mem_filter.1 hx
      exact ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩, hxy⟩

/-- The far terms are long. -/
theorem far_size (t : TermData N D ℓ hn) (hR : ∀ i ≤ n + 1, 11 ≤ C.R i) (ht : ¬ t.near) :
    6 * (C.L : ℝ) ^ (n + 1 - (t.scale : ℕ)) ≤
      (C.pi t.scale ((Nat.lt_succ_iff.1 t.scale.2).trans (Nat.le_of_succ_le hn))).linSize t.X := by
  obtain ⟨y, hy, z, hz, hyz⟩ := t.near_large
  have hs : (t.scale : ℕ) ≤ n := Nat.lt_succ_iff.1 t.scale.2
  exact linSize_of_not_isNear ℓ hn hs t.isConn t.w_le t.r_le (hR _ (hs.trans (Nat.le_succ n))) (hR _ le_rfl) hy hz hyz ht

end TermData

variable {D : DomainSeq C.toScales C.eM C.eM_le_mT R₀} {hG : G.LieInput} {rM : ℝ} {F : WalkNums} {hn : n + 1 ≤ C.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq D.toSeqDom n).mM} {hC : RetainedBaseCells (oldSeq D.toSeqDom n) mw} {Q : PairSetting hG D.toSeqDom}
  {U : Config N (SequenceAverages.N0 D.toSeqDom)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  {ΩD : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} [Fact (D.toSeqDom.IsWide ΩD)] {O : StepObjs hG rM F (S := D.toSeqDom) (n := n) hn hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {U' : Config N (SequenceAverages.N0 (WalkFamilies.walkSeq D.toSeqDom n mw hmw' hC))}
  {v : Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq D.toSeqDom n mw hmw' hC)) ×
    Form2 N (SequenceAverages.N0 (WalkFamilies.walkSeq D.toSeqDom n mw hmw' hC)) ×
      Form0 N (SequenceAverages.N0 (WalkFamilies.walkSeq D.toSeqDom n mw hmw' hC)) ×
        Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq D.toSeqDom n mw hmw' hC))} {g : ℝ}
  {A : Form1 N (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n)} {V : Config N (SequenceAverages.N0 D.toSeqDom)}
  {A' : Form1 N (SequenceAverages.N0 D.toSeqDom)} {α Bb : ℝ}

/-- **The hypotheses of `prop:boundary-potentials` for the terms of a label**: beside the numbers, the pair, and the functions of the
terms (`cor:boundary-membership`), only the count of `lem:boundary-geometry`(iv) for the near terms is supposed. -/
theorem boundarySetting (ℓ : Label C n) (hL : 15 ≤ C.L) (hR : ∀ i ≤ n + 1, 11 ≤ C.R i)
    (hΩ : DistGE (8 * (C.M * C.R (n + 1) * C.L ^ (n + 1))) (D.Ω (n + 1)) (ℓ.Z n)) (hΛ : ℓ.Λ n ⊆ D.Ω n)
    {ι : Type*} {T : Finset ι} (τ : ι → TermData N D ℓ hn) {w : ι → ℝ} {Nc : Fin (n + 1) → ℝ} {κ B₀ η ts cζ : ℝ}
    {Y : Finset (scaleGrid D.toSeqDom n).Idx}
    (hdata : ∀ i ∈ T, ((τ i).toTerm hL (hR _ le_rfl) hΩ).idx.hat ⊆ Y → FieldData O U' v g A ((τ i).toTerm hL (hR _ le_rfl) hΩ).idx.hat
      (Y \ ((τ i).toTerm hL (hR _ le_rfl) hΩ).idx.hat))
    (hnums : FieldNums O (Quad.move U' v) g A Bb) (hβ : F.β ≤ 1)
    (hLω : (C.L : ℝ) ^ 3 * layerOmega D.toSeqDom F ≤ 1)
    (hV : ∀ μ x, V μ x ∈ G.carrier) (hα : 0 ≤ α) (hα1 : 6 * (C.L : ℝ) ^ 3 * α ≤ 1)
    (hpair : ∀ i ∈ T, PairOver (n := n) (mw := mw) (hmw' := hmw') (hC := hC) (Quad.move U' v).U V A' α
      (fineSet D.toSeqDom (C.toScales.toTorus (τ i).dom)))
    (hterm : ∀ i ∈ T, GuardedFam hG D.toSeqDom (C.toScales.toTorus (τ i).dom) (C.toScales.toTorus (τ i).inner) n F.β V ts
      (nearFactor D.toSeqDom n F (4 * reach C n)) (τ i).Φ
        (w i * Real.exp (-(κ * ((τ i).toTerm hL (hR _ le_rfl) hΩ).idx.size))))
    (hw : ∀ i ∈ T, 0 ≤ w i) (hη : 0 < η) (hηt : η < ts) (hη₀ : 2 * (C.L : ℝ) ^ 3 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb ≤ η)
    (hcζ : 0 ≤ cζ) (hζ : ∀ (k : Fin 4 → Fin (StepCubes.stepQ D.toSeqDom n)) X,
      ZetaBounds D.toSeqDom X n cζ (StepCubes.stepZeta D.toSeqDom n k))
    (hcount : ∀ (i : Fin (n + 1)) (Δ : (FinerIdx.grid (S := D.toSeqDom) (Nat.le_of_succ_le hn) i).Idx),
      ∑ t ∈ T.filter (fun i => (τ i).near) with max (D.topLayer n (τ t).supp) (τ t).scale = (i : ℕ) ∧
        Δ ∈ CubeGrid.cover (FinerIdx.grid (S := D.toSeqDom) (Nat.le_of_succ_le hn) ((τ t).toTerm hL (hR _ le_rfl) hΩ).idx.1)
          (FinerIdx.grid (S := D.toSeqDom) (Nat.le_of_succ_le hn) i) ((τ t).toTerm hL (hR _ le_rfl) hΩ).idx.2,
          w t * Real.exp (-((kappaC + 1) * ((τ t).toTerm hL (hR _ le_rfl) hΩ).idx.size)) ≤ Nc i)
    (hinj : ∀ i ∈ T, ∀ i' ∈ T, ¬ (τ i).near → ¬ (τ i').near → ((τ i).toTerm hL (hR _ le_rfl) hΩ).idx =
      ((τ i').toTerm hL (hR _ le_rfl) hΩ).idx → i = i')
    (hfar : ∀ i ∈ T, ¬ (τ i).near → w i ≤ B₀) (hB₀ : 0 ≤ B₀) :
    BoundarySetting (S := D.toSeqDom) O U' v g A V A' α T (fun i => (τ i).toTerm hL (hR _ le_rfl) hΩ) (fun i => (τ i).near) w
      (4 * reach C n) Nc κ B₀ Bb η ts cζ Y where
  data := hdata
  nums := hnums
  L11 := (by norm_num : 11 ≤ 15).trans hL
  β_le := hβ
  Lω := hLω
  V_mem := hV
  α_nonneg := hα
  α_le := hα1
  pair := hpair
  layer i _ x hx := by
    obtain ⟨y, rfl⟩ := exists_cast_eq D x
    have h0 : y ∈ (τ i).dom := Scales.emb_mem_toTorus.1 (D.ef_cast_eq_emb y ▸ hx)
    have h1 := (τ i).dom_subset h0
    exact DomainSeq.oldScale_le_topLayer hmw' hC h1
  term := hterm
  w_nonneg := hw
  η_pos := hη
  η_lt := hηt
  η₀_le := hη₀
  cζ_nonneg := hcζ
  zeta := hζ
  d₀_pos := by
    have := pow_le_reach (C := C) (n := n)
    omega
  ball x z hz hd := ball_subset ℓ hΩ hΛ x z hz hd
  near_dist i _ hnear := (τ i).near_dist hΩ hnear
  inner_dist i _ := (τ i).inner_dist hΩ
  near_count := hcount
  far_size i _ hnear := by
    have h1 := (τ i).far_size hR hnear
    rw [CubeGrid.linSize_eq_size _ (τ i).isConn] at h1
    have h2 : ((τ i).toTerm hL (hR _ le_rfl) hΩ).idx.size = _ :=
      CubeGrid.linSize_eq_size (FinerIdx.grid (S := D.toSeqDom) (Nat.le_of_succ_le hn) (τ i).scale) (X := (τ i).X) (τ i).isConn
    rw [h2]
    exact h1
  far_inj := hinj
  far_w := hfar
  B₀_nonneg := hB₀

end Label

end CoreLean.WilsonLoop

end
