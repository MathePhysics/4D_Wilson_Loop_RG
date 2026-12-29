module

public import CoreLean.WilsonLoop.Core.PairLocality
public import CoreLean.WilsonLoop.Core.BoundaryInvariance

@[expose] public section

/-!
# The potentials of the boundary terms are functions of the pair

`prop:boundary-potentials-pairs`(ii), (v) (Core, `BALABAN_CORE.tex`): `𝐕_𝐁(Y; q, A)` depends on the pair `(𝐔, 𝐉)` of the quadruple on `Y` only, and it is invariant
under the gauge transformations with values in `G`.

* `rangedField_transform_pair`: the form `𝓗°(s)` at two quadruples whose pairs are transforms of each other on the cubes of `X ∪ Z`.
* `reachPot_transform_pair`, `BoundarySetting.boundaryPot_transform_pair`: the potentials.
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {hG : G.LieInput} {S : SeqDom} {n : ℕ} {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
  {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC
set_option hygiene false in
local notation "gT" => wcells S n mw hmw' hC

variable {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {U₁ U' : Config N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))}
  {v₁ v' : Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
    Form2 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
      Form0 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
        Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))} {g : ℝ}
  {A A₂ : Form1 N (nn (hS S) S.mT S.k n)} {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **The form `𝓗°(s)` at two quadruples whose pairs are transforms of each other on the cubes of `X ∪ Z` in the zone of the walks**: the configurations at the bonds and the second entries at
the interior bonds. -/
theorem rangedField_transform_pair {X Z : Finset (scaleGrid S n).Idx} (h : FieldData O U₁ v₁ g A X Z) (hmM : 3 ≤ mw) (h' : FieldData O U' v' g A₂ X Z)
    (hle : G.carrier ≤ G.complexified) (hu : ∀ x, u x ∈ G.carrier) (hq : VOk G (Quad.move U₁ v₁)) (hq' : VOk G (Quad.move U' v'))
    (hU : ∀ μ x, x ∈ (TT).ef ⁻¹' gset S n (X ∪ Z) ∩ walkZone O.hD F.RW → x + unit _ μ ∈ (TT).ef ⁻¹' gset S n (X ∪ Z) ∩ walkZone O.hD F.RW →
      (Quad.move U' v').U μ x = ((Quad.move U₁ v₁).gauge u).U μ x)
    (hJ : ∀ μ x, IsInteriorBond (TT) ((TT).ef ⁻¹' gset S n (X ∪ Z) ∩ walkZone O.hD F.RW) μ x → (Quad.move U' v').J μ x = ((Quad.move U₁ v₁).gauge u).J μ x)
    (h16 : 16 * Real.exp (112 * κp) * retainedTripleSetLayerNorm
      (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z)) (fun _ => 1)
        (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z))
          (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ v₁) A)) ≤ c₁₂)
    (hrow : ∀ b : retainedTripleSetRows (S := TT) (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z)),
      rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U' v') A₂ b.val =
        Ad (u (BlockFormDirichlet.LayerBump.initialFine (TT) b.val))
          (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ v₁) A b.val))
    {p : (scaleGrid S n).Idx → ℂ} (hp : ∀ Δ, ‖p Δ‖ < Real.exp κp) :
    rangedField O (Quad.move U' v') g A₂ X Z p = AdF1 u (rangedField O (Quad.move U₁ v₁) g A X Z p) := by
  -- the quadruple with the configuration of `q` whose transform has the forms of `q'`
  obtain ⟨u', hu'⟩ : ∃ u' : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, u' = fun x => (u x)⁻¹ := ⟨_, rfl⟩
  have huu : ∀ x, u' x * u x = 1 := fun x => by rw [hu']; exact inv_mul_cancel _
  have huu' : ∀ x, u x * u' x = 1 := fun x => by rw [hu']; exact mul_inv_cancel _
  have hu'G : ∀ x, u' x ∈ G.carrier := fun x => by rw [hu']; exact G.carrier.inv_mem (hu x)
  obtain ⟨mid, hmid⟩ : ∃ mid : Quad (TT) N, mid = ⟨((Quad.move U₁ v₁).gauge u).U, (Quad.move U' v').K, (Quad.move U' v').ψ, (Quad.move U' v').p⟩ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : Quad (TT) N, r = mid.gauge u' := ⟨_, rfl⟩
  have hrU : r.U = (Quad.move U₁ v₁).U := by
    rw [hr, hmid]
    have e := congrArg Quad.U (quad_gauge_gauge_inv (Quad.move U₁ v₁) huu)
    exact e
  have hrg : r.gauge u = mid := by rw [hr]; exact quad_gauge_gauge_inv mid huu'
  have hEq : mid.EqOn (Quad.move U' v') ((TT).ef ⁻¹' gset S n (X ∪ Z) ∩ walkZone O.hD F.RW) := by
    rw [hmid]
    exact ⟨fun _ _ => rfl, fun μ x h1 h2 => ⟨(hU μ x h1 h2).symm, rfl⟩, fun _ _ _ _ _ _ _ => rfl⟩
  have hrok : VOk G r := by
    refine ⟨fun μ x => by rw [hrU]; exact hq.1 μ x, fun μ ν x => ?_⟩
    rw [hr, hmid]
    exact (congrArg (Ad (u' x)) (hq'.2 μ ν x)).trans (map_neg (AdL (u' x)) _)
  have hrJ : ∀ μ x, IsInteriorBond (TT) ((TT).ef ⁻¹' gset S n (X ∪ Z) ∩ walkZone O.hD F.RW) μ x → r.J μ x = (Quad.move U₁ v₁).J μ x := fun μ x hI => by
    have e1 : mid.J μ x = (Quad.move U' v').J μ x := by
      rw [hmid]
      exact quadJ_congr_interior (Φ := Quad.move U' v') hI (fun ν y h1 h2 => (hU ν y h1 h2).symm) rfl rfl rfl
    have e2 : r.J μ x = Ad (u' x) (mid.J μ x) := by
      rw [hr]; exact congrFun (congrFun (WalkFamilies.J_gauge mid u') μ) x
    have e3 : ((Quad.move U₁ v₁).gauge u).J μ x = Ad (u x) ((Quad.move U₁ v₁).J μ x) :=
      congrFun (congrFun (WalkFamilies.J_gauge (Quad.move U₁ v₁) u) μ) x
    have e4 : ∀ M : Mat, Ad (u' x) (Ad (u x) M) = M := fun M =>
      (Ad_mul (u' x) (u x) M).symm.trans ((congrArg (fun w => Ad w M) (huu x)).trans (Ad_one M))
    rw [e2, e1, hJ μ x hI, e3]
    exact e4 _
  have hmv : LieCQuad G ((0 : Form1 N (SequenceAverages.N0 (TT))), mid.K, mid.ψ, mid.p) := by
    rw [hmid]
    exact ⟨fun _ _ => (G.lieCSubmodule hG).zero_mem, h'.lie.2.1, h'.lie.2.2.1, h'.lie.2.2.2⟩
  have hvr : LieCQuad G ((0 : Form1 N (SequenceAverages.N0 (TT))), r.K, r.ψ, r.p) := by
    rw [hr]
    exact ⟨fun _ _ => (G.lieCSubmodule hG).zero_mem, fun μ ν x => GaugeGroup.Ad_mem_lieC hG (hle (hu'G x)) (hmv.2.1 μ ν x),
      fun x => GaugeGroup.Ad_mem_lieC hG (hle (hu'G x)) (hmv.2.2.1 x), fun μ x => GaugeGroup.Ad_mem_lieC hG (hle (hu'G x)) (hmv.2.2.2 μ x)⟩
  have hrm : Quad.move r.U ((0 : Form1 N (SequenceAverages.N0 (TT))), r.K, r.ψ, r.p) = r := quad_eq_move r
  have hmm : Quad.move mid.U ((0 : Form1 N (SequenceAverages.N0 (TT))), mid.K, mid.ψ, mid.p) = mid := quad_eq_move mid
  have hrows : rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g r A = rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ v₁) A := by
    unfold rowsQ; rw [hrU]
  have hrd : FieldData O r.U ((0 : Form1 N (SequenceAverages.N0 (TT))), r.K, r.ψ, r.p) g A X Z := by
    refine ⟨hvr, fun μ ν x => hrok.2 ν μ x, ?_, fun W hW => ?_, h'.disj⟩
    · rw [hrm, hr]
      exact admissible_QXT_gauge hG hle hu'G (admissible_QXT_eqOn_cubes G F.ccube F.cE F.RX γ F.β h'.adm hEq fun q r hq hr hs => Set.subset_inter hs (enl_subset_walkZone hq hr))
    · rw [hrm, hrows]; exact h.small W hW
  -- the forms at `r` and at `q`
  have hf : rangedField O r g A X Z p = rangedField O (Quad.move U₁ v₁) g A X Z p := rangedField_rep hmM hq hrok h.adm (hrm ▸ hrd.adm) hrU hrJ p
  funext μ x
  by_cases hx : S.ef x ∈ gset S n (X ∪ Z)
  · have h3 := rangedField_transform hrd h' (Ug := mid.U) (vg := ((0 : Form1 N (SequenceAverages.N0 (TT))), mid.K, mid.ψ, mid.p))
      hmv (fun μ ν x => by rw [hmid]; exact hq'.2 ν μ x) (fun x => hle (hu x))
      (fun x M => by rw [SmallPlaquettes.norm_Ad_unitary G (hu x)]; linarith only [norm_nonneg M]) (by rw [hrm, hmm]; exact hrg)
      (by rw [hmm]; exact hEq) (by rw [hrm, hrows]; exact h16) (by rw [hrm, hrows]; exact hrow) hp hx μ
    rw [hrm, hf] at h3
    exact h3
  · refine (rangedField_eq_zero h' hp hx μ).trans ?_
    exact ((congrArg (Ad (u x)) (rangedField_eq_zero h hp hx μ)).trans (map_zero (AdL (u x)))).symm

/-- **The potentials of constituents with long links at two quadruples whose pairs are transforms of each other on `Y`.** -/
theorem reachPot_transform_pair {ι : Type*} {T : Finset ι} {c : ι → ReachConstituent N S n} {Y : Finset (scaleGrid S n).Idx} (hκ : 0 < κp) (hmM : 3 ≤ mw)
    {K' : ι → Form1 N (SequenceAverages.N0 S) → ℂ}
    (hr : ∀ i, ∀ H H' : Form1 N (SequenceAverages.N0 S), (∀ μ x, S.ef x ∈ gset S n (c i).Yn → H μ x = H' μ x) → K' i H = K' i H')
    (hv : ∀ i, ∀ H : Form1 N (SequenceAverages.N0 S), (∀ μ x, S.ef x ∈ gset S n (c i).S₀ → H μ x = 0) → K' i H = 0)
    (hd : ∀ i ∈ T, (c i).X ⊆ Y → FieldData O U₁ v₁ g A (c i).X (Y \ (c i).X))
    (hd' : ∀ i ∈ T, (c i).X ⊆ Y → FieldData O U' v' g A₂ (c i).X (Y \ (c i).X))
    (hle : G.carrier ≤ G.complexified) (hu : ∀ x, u x ∈ G.carrier) (hq : VOk G (Quad.move U₁ v₁)) (hq' : VOk G (Quad.move U' v'))
    (hU : ∀ μ x, x ∈ (TT).ef ⁻¹' gset S n Y → x + unit _ μ ∈ (TT).ef ⁻¹' gset S n Y → (Quad.move U' v').U μ x = ((Quad.move U₁ v₁).gauge u).U μ x)
    (hJ : ∀ μ x, IsInteriorBond (TT) ((TT).ef ⁻¹' gset S n Y) μ x → (Quad.move U' v').J μ x = ((Quad.move U₁ v₁).gauge u).J μ x)
    (h16 : ∀ i ∈ T, (c i).X ⊆ Y → 16 * Real.exp (112 * κp) * retainedTripleSetLayerNorm
      (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT ((c i).X))) (gT (Y \ (c i).X))) (fun _ => 1)
        (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT ((c i).X))) (gT (Y \ (c i).X)))
          (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ v₁) A)) ≤ c₁₂)
    (hrow : ∀ i ∈ T, (c i).X ⊆ Y → ∀ b : retainedTripleSetRows (S := TT)
      (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT ((c i).X))) (gT (Y \ (c i).X))),
      rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U' v') A₂ b.val =
        Ad (u (BlockFormDirichlet.LayerBump.initialFine (TT) b.val))
          (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ v₁) A b.val))
    (hK : ∀ i ∈ T, (c i).X ⊆ Y → ∀ p : (scaleGrid S n).Idx → ℂ, (∀ Δ, ‖p Δ‖ < Real.exp κp) →
      rangedField O (Quad.move U' v') g A₂ (c i).X (Y \ (c i).X) p = AdF1 u (rangedField O (Quad.move U₁ v₁) g A (c i).X (Y \ (c i).X) p) →
        K' i (AdF1 u (rangedField O (Quad.move U₁ v₁) g A (c i).X (Y \ (c i).X) p)) =
          (c i).K (rangedField O (Quad.move U₁ v₁) g A (c i).X (Y \ (c i).X) p)) :
    reachPot O (Quad.move U' v') g A₂ T (fun i => (c i).withK (K' i) (hr i) (hv i)) Y = reachPot O (Quad.move U₁ v₁) g A T c Y := by
  rw [reachPot_filter, reachPot_filter (c := c)]
  unfold reachPot rangedPotential
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun σ _ => ?_
  obtain ⟨hiT, hiY⟩ : i ∈ T ∧ (c i).X ⊆ Y := Finset.mem_filter.1 hi
  have hXY : (c i).X ∪ (Y \ (c i).X) = Y := Finset.union_sdiff_of_subset hiY
  refine congrArg (HSMul.hSMul _) (term_congr_open _ σ (Real.one_lt_exp_iff.2 hκ) fun s hs => ?_)
  have hp := norm_extPar_lt (n := n) (Real.exp_pos κp) hs
  have h1 := rangedField_transform_pair (hd i hiT hiY) hmM (hd' i hiT hiY) hle hu hq hq' (by rw [hXY]; exact fun μ x h1 h2 => hU μ x h1.1 h2.1)
    (by rw [hXY]; exact fun μ x hx => hJ μ x (isInteriorBond_mono Set.inter_subset_left hx)) (h16 i hiT hiY) (hrow i hiT hiY) hp
  exact (congrArg (K' i) h1).trans (hK i hiT hiY _ hp h1)

namespace BoundarySetting

variable {V V₂ : Config N (SequenceAverages.N0 S)} {A' A₂' : Form1 N (SequenceAverages.N0 S)} {α Bb : ℝ}
  {ι : Type*} {T : Finset ι} {τ : ι → BoundaryTerm N S n hj.le} {near : ι → Prop} {w : ι → ℝ} {d₀ : ℕ}
  {Nc : Fin (n + 1) → ℝ} {κ B₀ η ts cζ : ℝ} {Y : Finset (scaleGrid S n).Idx}

/-- **`prop:boundary-potentials-pairs`(ii), (v)**: the potentials at two quadruples whose pairs are transforms of each other on `Y`, with terms
`Φ'_i(Ad_u𝐇) = Φ_i(𝐇)` at the forms of the family. -/
theorem boundaryPot_transform_pair (h : BoundarySetting O U₁ v₁ g A V A' α T τ near w d₀ Nc κ B₀ Bb η ts cζ Y) (hκ : 0 < κp) (hmM : 3 ≤ mw)
    {Φ' : ι → Form1 N (SequenceAverages.N0 S) → ℂ} (hr : ∀ i, FormReads (τ i).dom (Φ' i))
    (h' : BoundarySetting O U' v' g A₂ V₂ A₂' α T (fun i => (τ i).withΦ (Φ' i) (hr i)) near w d₀ Nc κ B₀ Bb η ts cζ Y)
    (hle : G.carrier ≤ G.complexified) (hu : ∀ x, u x ∈ G.carrier) (hq : VOk G (Quad.move U₁ v₁)) (hq' : VOk G (Quad.move U' v'))
    (hU : ∀ μ x, x ∈ (TT).ef ⁻¹' gset S n Y → x + unit _ μ ∈ (TT).ef ⁻¹' gset S n Y → (Quad.move U' v').U μ x = ((Quad.move U₁ v₁).gauge u).U μ x)
    (hJ : ∀ μ x, IsInteriorBond (TT) ((TT).ef ⁻¹' gset S n Y) μ x → (Quad.move U' v').J μ x = ((Quad.move U₁ v₁).gauge u).J μ x)
    (h16 : ∀ i ∈ T, (τ i).idx.hat ⊆ Y → 16 * Real.exp (112 * κp) * retainedTripleSetLayerNorm
      (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT (τ i).idx.hat)) (gT (Y \ (τ i).idx.hat))) (fun _ => 1)
        (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT (τ i).idx.hat)) (gT (Y \ (τ i).idx.hat)))
          (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ v₁) A)) ≤ c₁₂)
    (hrow : ∀ i ∈ T, (τ i).idx.hat ⊆ Y → ∀ b : retainedTripleSetRows (S := TT)
      (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT (τ i).idx.hat)) (gT (Y \ (τ i).idx.hat))),
      rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U' v') A₂ b.val =
        Ad (u (BlockFormDirichlet.LayerBump.initialFine (TT) b.val))
          (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ v₁) A b.val))
    (hΦ : ∀ i ∈ T, (τ i).idx.hat ⊆ Y → ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν x, H ν x ∈ G.lieC) → ∀ h < ts,
      FieldBounds S (τ i).dom n V F.β h H → FieldBounds S (τ i).inner n V F.β (h * nearFactor S n F d₀) H →
      FieldBounds S (τ i).dom n V₂ F.β h (AdF1 u H) → FieldBounds S (τ i).inner n V₂ F.β (h * nearFactor S n F d₀) (AdF1 u H) → Φ' i (AdF1 u H) = (τ i).Φ H) :
    boundaryPot O (Quad.move U' v') g A₂ T (fun i => (τ i).withΦ (Φ' i) (hr i)) Y = boundaryPot O (Quad.move U₁ v₁) g A T τ Y := by
  set c : (Σ _ : ι, Fin 4 → Fin (StepCubes.stepQ S n)) → ReachConstituent N S n := fun x =>
    (τ x.1).reachTerm.constituent (mem_stepSupp hj.le) x.2 with hcdef
  set c' : (Σ _ : ι, Fin 4 → Fin (StepCubes.stepQ S n)) → ReachConstituent N S n := fun x =>
    ((τ x.1).withΦ (Φ' x.1) (hr x.1)).reachTerm.constituent (mem_stepSupp hj.le) x.2 with hcdef'
  refine reachPot_transform_pair (c := c) (T := T.sigma fun i => stepActive S n (τ i).nat) (Y := Y) hκ hmM
    (K' := fun x => (c' x).K) (fun x => (c' x).reads) (fun x => (c' x).vanishes)
    (fun x hx hX => h.data x.1 (Finset.mem_sigma.1 hx).1 hX) (fun x hx hX => h'.data x.1 (Finset.mem_sigma.1 hx).1 hX) hle hu hq hq'
    hU hJ (fun x hx hX => h16 x.1 (Finset.mem_sigma.1 hx).1 hX) (fun x hx hX => hrow x.1 (Finset.mem_sigma.1 hx).1 hX)
    fun x hx hX p hp hfull => ?_
  obtain ⟨i, k⟩ := x
  have hi : i ∈ T := (Finset.mem_sigma.1 hx).1
  have hb := h.fieldBounds hi hX hp
  have hbi := h.fieldBounds_inner hi hX hp
  have hb₂ := h'.fieldBounds hi hX hp
  have hbi₂ := h'.fieldBounds_inner hi hX hp
  have hR := rangedField_mem_lieC O (Quad.move U₁ v₁) g A (τ i).idx.hat (Y \ (τ i).idx.hat) p
  obtain ⟨hw0, hw1⟩ := h.weight_mem i
  have e₂ : rangedField O (Quad.move U' v') g A₂ (τ i).idx.hat (Y \ (τ i).idx.hat) p =
      AdF1 u (rangedField O (Quad.move U₁ v₁) g A (τ i).idx.hat (Y \ (τ i).idx.hat) p) := hfull
  change FieldBounds S (τ i).dom n V₂ F.β (η * (((S.L : ℝ) ^ 3 * layerOmega S F) ^ (n -
      (τ i).lay - 1) * (if near i then nearFactor S n F d₀ else 1)))
    (rangedField O (Quad.move U' v') g A₂ (τ i).idx.hat (Y \ (τ i).idx.hat) p) at hb₂
  change FieldBounds S (τ i).inner n V₂ F.β (η * (((S.L : ℝ) ^ 3 * layerOmega S F) ^ (n -
      (τ i).lay - 1) * (if near i then nearFactor S n F d₀ else 1)) * nearFactor S n F d₀)
    (rangedField O (Quad.move U' v') g A₂ (τ i).idx.hat (Y \ (τ i).idx.hat) p) at hbi₂
  rw [e₂] at hb₂ hbi₂
  set ε := ((S.L : ℝ) ^ 3 * layerOmega S F) ^ (n - (τ i).lay - 1) *
      (if near i then nearFactor S n F d₀ else 1) with hε
  have hη : 0 < η * ε := mul_pos h.η_pos hw0
  have hlt : η * ε < ts := (mul_le_of_le_one_right h.η_pos.le hw1).trans_lt h.η_lt
  refine cauchyConstituent_transform (StepCubes.stepZeta S n k) (AdF1 u) (AdF1_scaleForm u) fun t ht => ?_
  have ht1 : ‖((t : ℝ) : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
  have hc0 := h.cζ_nonneg
  have hr0 : 0 < (ts - η * ε) / ((1 + 3 * cζ) * (η * ε)) := div_pos (sub_pos.2 hlt) (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr0] with σ hσ
  have hσ' := mem_ball_zero_iff.1 hσ
  rw [lt_div_iff₀ (by positivity)] at hσ'
  have k₁ : ∀ {D : Set (Tor (ellT S.L S.mT))} {W : Config N (SequenceAverages.N0 S)} {H : Form1 N (SequenceAverages.N0 S)}, (∀ μ x, W μ x ∈ G.carrier) →
      FieldBounds S D n W F.β (η * ε) H → FieldBounds S D n W F.β (1 * (η * ε) + ‖σ‖ * ((1 + 3 * cζ) * (η * ε))) (scaleForm (fun x => (t : ℂ) + σ * StepCubes.stepZeta S n k x) H) := by
    intro D W H hW hH
    rw [FieldFam.scaleForm_eq]
    exact (hH.smul ht1).add ((hH.zeta hj.le hW h.β_le hc0 (h.zeta k _)).smul le_rfl)
  have k₂ : ∀ {D : Set (Tor (ellT S.L S.mT))} {W : Config N (SequenceAverages.N0 S)} {H : Form1 N (SequenceAverages.N0 S)}, (∀ μ x, W μ x ∈ G.carrier) →
      FieldBounds S D n W F.β (η * ε * nearFactor S n F d₀) H →
        FieldBounds S D n W F.β ((1 * (η * ε) + ‖σ‖ * ((1 + 3 * cζ) * (η * ε))) * nearFactor S n F d₀) (scaleForm (fun x => (t : ℂ) + σ * StepCubes.stepZeta S n k x) H) := by
    intro D W H hW hH
    rw [FieldFam.scaleForm_eq]
    exact ((hH.smul ht1).add ((hH.zeta hj.le hW h.β_le hc0 (h.zeta k _)).smul le_rfl)).mono_h (le_of_eq (by ring))
  refine hΦ i hi hX _ (FieldFam.scaleForm_mem hR hG _) (1 * (η * ε) + ‖σ‖ * ((1 + 3 * cζ) * (η * ε))) (by linarith only [hσ']) (k₁ h.V_mem hb) (k₂ h.V_mem hbi) ?_ ?_
  · rw [AdF1_scaleForm]; exact k₁ h'.V_mem hb₂
  · rw [AdF1_scaleForm]; exact k₂ h'.V_mem hbi₂

end BoundarySetting

end CoreLean.WilsonLoop

end
