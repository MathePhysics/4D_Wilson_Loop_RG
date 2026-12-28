module

public import CoreLean.LAV5
public import CoreLean.LAV1

@[expose] public section

/-! # `prop:localised-action`(v): `𝐕_g(Y)` and `𝐕_J(Y)` vanish unless `Y` meets `𝒪`

BALABAN_CORE.tex, proof of `prop:localised-action`(v): "the first two terms vanish unless `Y` meets `𝒪`".
* `VgQ_eq_zero_far`: at a quadruple admissible on the torus and at `A` near `0` (the data small near `A`), `𝐕_g(Y)`
  with the unions `Y_y` vanishes if `Y` does not meet `𝒪`: no block of `Γ_{n+1}` has the union `Y` (its point lies in
  its union and in `Ω_{n+1}`), and the cube terms vanish near `0` and at `A` (`cubeTQ_eq_zero_far`), so with their
  Taylor polynomials (`Vg_eq_zero_of`).
* `VJQ_eq_zero_far`: no bond of `𝖼(𝒪)` or `𝖻(𝒪)` has a union `Y_r` which does not meet `𝒪` (the central bond of a
  bond of `𝖼(𝒪)` lies in `𝖻(𝒪)`, `central_mem_bO`; `meet_of_bO`).
* `Vg_eq_VgQ_bg`, `VJ_eq_VJQ_bg`: the functions of (i), with the centred cube functions `F` of the background, `gaugeY`,
  and `jacR`, are `VgQ`, `VJQ` at the background quadruple for `‖A‖` below a radius at which the data are small (the
  argument of `remainder_local_iQ` for one union: `cube_term_sigma`, `Vg_congr`). -/

open scoped Classical Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **`𝐕_g(Y)` vanishes at a union `Y` which does not meet `𝒪`** (see the module documentation). -/
theorem VgQ_eq_zero_far {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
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
    (hmn : S.mM + n ≤ (TT).mT + (TT).k) (hn1 : n + 1 ≤ S.k) (hM2 : 2 ≤ S.L ^ S.mM) (hκ : 0 < κ₁)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (hcO : ∀ c ∈ cset, c ∈ cO S n) (hbO : ∀ b ∈ bset, b ∈ bO S n)
    (hcb : ∀ c ∈ cset, cb (hS S) S.mT S.k n c ∈ bset) (rM g : ℝ)
    (U : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT)))
    (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ
      (Quad.move U v))
    (h𝔟n : ∀ᶠ A' in 𝓝 (0 : Form1 N (nn (hS S) S.mT S.k n)),
      ∀ (Yc : Set (Tor (ellT (TT).L (TT).mT))) (σ : Finset (Tor (ellT (TT).L (TT).mT))),
        Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n Yc σ) (fun _ => 1)
          (rowsOf (ZSigma hD S.mM n Yc σ) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A')) ≤ c₁₂)
    (A : Form1 N (nn (hS S) S.mT S.k n))
    (h𝔟s : ∀ (Yc : Set (Tor (ellT (TT).L (TT).mT))) (σ : Finset (Tor (ellT (TT).L (TT).mT))),
      Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n Yc σ) (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n Yc σ) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    (Y : Finset (Tor (ellT (TT).L (TT).mT))) (hYL : Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset)
    (hY : ¬ ((⋃ c ∈ (Y : Set (Tor (ellT (TT).L (TT).mT))), cell (piSide (S := TT) S.mM n) c) ∩ S.Ω (n + 1)).Nonempty) :
    VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) (Quad.move U v) Y A = 0 := by
  have hYU : RetainedSmallField.IsCubeUnion S (RetainedSmallField.gridSide S (S.L ^ S.mM) n)
      (⋃ c ∈ (Y : Set (Tor (ellT (TT).L (TT).mT))), cell (piSide (S := TT) S.mM n) c) :=
    ⟨(Y : Set (Tor (ellT (TT).L (TT).mT))), fun c hc => (Set.Finite.mem_toFinset _).1 (hYL (Finset.mem_coe.1 hc)), rfl⟩
  have hfarB : ∀ μ z, levelPoint S n z ∈ ⋃ c ∈ (Y : Set (Tor (ellT (TT).L (TT).mT))),
      cell (piSide (S := TT) S.mM n) c → (μ, z) ∉ bset := fun μ z hz hb =>
    hY (RetainedSmallField.meet_of_bO S hn1 hM2 hYU (b := (μ, z)) (hbO _ hb) hz)
  unfold VgQ
  refine Vg_eq_zero_of _ _ _ _ _ _ _ Y A (fun k _ hkY => ?_) ?_
  · refine ⟨h𝔟n.mono fun A' hA' => ?_, cubeTQ_eq_zero_far S n mw hmw' hC hD hG hPF hmn hn1 hκ cset bset hcb
      rM g U v hv hskew hadm A h𝔟s Y hfarB k hkY _ Finset.sdiff_subset⟩
    exact cubeTQ_eq_zero_far S n mw hmw' hC hD hG hPF hmn hn1 hκ cset bset hcb rM g U v hv hskew hadm A' hA'
      Y hfarB k hkY _ Finset.sdiff_subset
  · refine fun y hy hyY => hY ?_
    have hΓ := (Finset.mem_filter.1 hy).2
    refine ⟨levelPoint S (n + 1) y, ?_, hΓ.1.1⟩
    rw [← hyY]
    exact StepCubes.ballCells_ball (WalkFamilies.side_pos S n) _ _
      ((dist_self _).trans_lt (half_pos (WalkFamilies.side_pos S n)))

omit [NeZero N] in
/-- **`𝐕_J(Y)` vanishes at a union `Y` which does not meet `𝒪`** (see the module documentation). -/
theorem VJQ_eq_zero_far (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k) (hn1 : n + 1 ≤ S.k)
    (hM2 : 2 ≤ S.L ^ S.mM)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (hcO : ∀ c ∈ cset, c ∈ cO S n) (hbO : ∀ b ∈ bset, b ∈ bO S n) (rM g : ℝ) (Φ : Quad (TT) N)
    (Y : Finset (Tor (ellT (TT).L (TT).mT))) (hYL : Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset)
    (hY : ¬ ((⋃ c ∈ (Y : Set (Tor (ellT (TT).L (TT).mT))), cell (piSide (S := TT) S.mM n) c) ∩ S.Ω (n + 1)).Nonempty)
    (A : Form1 N (nn (hS S) S.mT S.k n)) :
    VJQ S n mw hmw' hC hG cset bset rM g (rUnion S n) Φ Y A = 0 := by
  have hYU : RetainedSmallField.IsCubeUnion S (RetainedSmallField.gridSide S (S.L ^ S.mM) n)
      (⋃ c ∈ (Y : Set (Tor (ellT (TT).L (TT).mT))), cell (piSide (S := TT) S.mM n) c) :=
    ⟨(Y : Set (Tor (ellT (TT).L (TT).mT))), fun c hc => (Set.Finite.mem_toFinset _).1 (hYL (Finset.mem_coe.1 hc)), rfl⟩
  have hball : ∀ x : Tor (ellT S.L S.mT), StepCubes.ballCells (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n) x = Y →
      x ∈ ⋃ c ∈ (Y : Set (Tor (ellT (TT).L (TT).mT))), cell (piSide (S := TT) S.mM n) c := fun x hx => by
    rw [← hx]
    exact StepCubes.ballCells_ball (WalkFamilies.side_pos S n) _ _
      ((dist_self _).trans_lt (half_pos (WalkFamilies.side_pos S n)))
  unfold VJQ VJ
  refine Finset.sum_eq_zero fun q hq' => ?_
  simp only [Finset.mem_filter] at hq'
  obtain ⟨hq, hqY⟩ := hq'
  exfalso
  rcases q with c | b
  · have hb := central_mem_bO S (by omega) c (hcO c (Finset.inl_mem_disjSum.1 hq))
    exact hY (RetainedSmallField.meet_of_bO S hn1 hM2 hYU hb (hball _ hqY))
  · have hb := hbO b (Finset.inr_mem_disjSum.1 hq)
    exact hY (RetainedSmallField.meet_of_bO S hn1 hM2 hYU hb (hball _ hqY))

/-- **The function `𝐕_J` of (i) is `VJQ` at the background quadruple.** -/
theorem VJ_eq_VJQ_bg (hG : G.LieInput) {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (g : ℝ)
    (Φ : Quad (TT) N) (hVref : σ.Vref = Vq (hS S) S.mT S.k Φ.U n)
    (Yr : (Fin 4 × CoarseL (hS S) S.mT S.k n) ⊕ (Fin 4 × FineL (hS S) S.mT S.k n) → Finset (Tor (ellT (TT).L (TT).mT)))
    (Y : Finset (Tor (ellT (TT).L (TT).mT))) (A : Form1 N (nn (hS S) S.mT S.k n)) :
    VJ (σ.cset.disjSum σ.bset) Yr (jacR hG σ g) Y A = VJQ S n mw hmw' hC hG σ.cset σ.bset rM g Yr Φ Y A := by
  unfold VJQ
  rw [jacR_eq_W, hVref]

/-- **The function `𝐕_g` of (i) is `VgQ` at the background quadruple** for `‖A‖ < ρ`, `ρ` a radius at which the data
are small (see the module documentation). -/
theorem Vg_eq_VgQ_bg (hG : G.LieInput) {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
    {KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ωT : IT → RWalk hD RW}
    {KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ a₃ a₅ : ℝ}
    (hPF : ∀ Yc, PFConclusions hG S.mM n Yc κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hMono : ∀ Yc, PFMono hG S.mM n Yc κ₁ β ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ a₃ a₅) (hκ : 0 < κ₁)
    (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (U' : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))
    (hUe : (Quad.move U' v).U = U) (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ
      (Quad.move U' v))
    (g : ℝ)
    (F : ∀ k : Fin 4 → Fin (StepCubes.stepQ (oldSeq S n) n), Form1 N (nn (hS S) S.mT S.k n) →
      (stepSigma0 S n mw hmw' hC hmn k → ℂ) → ℂ)
    (hF : ∀ k A p, F k A p =
      DirectAction.phiBox (StepCubes.stepZeta (oldSeq S n) n k) U (a0 (oldSeq S n))
        (formP (⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k, cell (StepCubes.stepSide (oldSeq S n) n) c)
          (paramField hG S.mM n (stepYc S n mw hmw' hC k) (stepSigma0 S n mw hmw' hC hmn k) ωH KH ω0 K0 ωT KT a₃ a₅
            (extendParam (stepSigma0 S n mw hmw' hC hmn k) p) (Quad.move U' v)
            (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (stepSigma0 S n mw hmw' hC hmn k))
              (rowsAll (S := TT) (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG
                (constraintRowL S n (Bprime σ ((g : ℂ) • A))))))).val) -
      DirectAction.phiBox (StepCubes.stepZeta (oldSeq S n) n k) U (a0 (oldSeq S n))
        (formP (⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k, cell (StepCubes.stepSide (oldSeq S n) n) c)
          (paramField hG S.mM n (stepYc S n mw hmw' hC k) (stepSigma0 S n mw hmw' hC hmn k) ωH KH ω0 K0 ωT KT a₃ a₅
            (extendParam (stepSigma0 S n mw hmw' hC hmn k) p) (Quad.move U' v)
            (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (stepSigma0 S n mw hmw' hC hmn k))
              (0 : LBond (TT) → Mat))).val))
    (hVref : σ.Vref = Vq (hS S) S.mT S.k (Quad.move U' v).U n) {ρ : ℝ} (hρ : 0 < ρ)
    (hsm : ∀ A' : Form1 N (nn (hS S) S.mT S.k n), ‖A'‖ < ρ →
      ∀ (Yc : Set (Tor (ellT (TT).L (TT).mT))) (σ₁ : Finset (Tor (ellT (TT).L (TT).mT))),
        Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n Yc σ₁) (fun _ => 1)
          (rowsOf (ZSigma hD S.mM n Yc σ₁)
            (rowsQ S n mw hmw' hC hG σ.cset σ.bset rM g (Quad.move U' v) A')) ≤ c₁₂)
    (Yy : Site (nn (hS S) S.mT S.k (n + 1)) → Finset (Tor (ellT (TT).L (TT).mT)))
    (Y : Finset (Tor (ellT (TT).L (TT).mT))) (A : Form1 N (nn (hS S) S.mT S.k n)) (hA : ‖A‖ < ρ) :
    Vg (g : ℂ) Finset.univ (fun k => stepCellsW S n mw hmw' hC k)
        (fun k => cubeT (stepSigma0 S n mw hmw' hC hmn k)
          (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := TT) S.mM n
            (stepCellsW S n mw hmw' hC k : Set (Tor (ellT (TT).L (TT).mT)))
            (finT τ : Set (Tor (ellT (TT).L (TT).mT))))
          (Finset.univ : Finset (stepSigma0 S n mw hmw' hC hmn k)).toList (F k))
        (Finset.univ.filter (fun y : Site (nn (hS S) S.mT S.k (n + 1)) => levelPoint S (n + 1) y ∈ S.Γ (n + 1)))
        Yy (gaugeY S n σ g) Y A =
      VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn σ.cset σ.bset rM g Yy (Quad.move U' v) Y A := by
  have hgau : gaugeY S n σ g = gaugeYW S n σ.cset σ.bset rM (Vq (hS S) S.mT S.k (Quad.move U' v).U n) g := by
    rw [gaugeY_eq_W, hVref]
  have hrows : ∀ A', rowsQ S n mw hmw' hC hG σ.cset σ.bset rM g (Quad.move U' v) A' =
      rowsAll (S := TT) (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG
        (constraintRowL S n (Bprime σ ((g : ℂ) • A')))) := fun A' => by
    simp only [rowsQ, ← hVref]
    rfl
  -- the cube terms agree on the ball of the radius `ρ`
  have hcube : ∀ (k : Fin 4 → Fin (StepCubes.stepQ (oldSeq S n) n)) (A' : Form1 N (nn (hS S) S.mT S.k n)),
      ‖A'‖ < ρ → ∀ σ'' : Finset (Tor (ellT (TT).L (TT).mT)),
      cubeT (stepSigma0 S n mw hmw' hC hmn k)
        (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := TT) S.mM n
          (stepCellsW S n mw hmw' hC k : Set (Tor (ellT (TT).L (TT).mT)))
          (finT τ : Set (Tor (ellT (TT).L (TT).mT))))
        (Finset.univ : Finset (stepSigma0 S n mw hmw' hC hmn k)).toList (F k) σ'' A' =
      cubeTQ (stepSigma0 S n mw hmw' hC hmn k)
        (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := TT) S.mM n
          (stepCellsW S n mw hmw' hC k : Set (Tor (ellT (TT).L (TT).mT)))
          (finT τ : Set (Tor (ellT (TT).L (TT).mT))))
        (Finset.univ : Finset (stepSigma0 S n mw hmw' hC hmn k)).toList
        (fun σ' A => cubeFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' σ.cset σ.bset rM g
          (Quad.move U' v) A) σ'' A' := by
    intro k A' hA' σ''
    refine cubeT_eq_cubeTQ _ _ _ _ _ A' (fun σ' _ => ?_) σ''
    have hσ₀ : ((stepSigma0 S n mw hmw' hC hmn k : Finset (Tor (ellT (TT).L (TT).mT))) :
        Set (Tor (ellT (TT).L (TT).mT))) ⊆ paramCubes (S := TT) S.mM n (stepYc S n mw hmw' hC k) := by
      intro c hc
      simpa only [stepSigma0, Finset.coe_filter, Set.Finite.mem_toFinset, paramCubes, Set.mem_ofPred_eq] using hc
    have hadm' := hadm.mono (Set.subset_univ (YSigma (S := TT) S.mM n (stepYc S n mw hmw' hC k)
      (stepSigma0 S n mw hmw' hC hmn k : Set (Tor (ellT (TT).L (TT).mT)))))
    have h𝔟s : ∀ σ₁ : Finset (Tor (ellT (TT).L (TT).mT)), σ₁ ⊆ stepSigma0 S n mw hmw' hC hmn k →
        Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) σ₁)
          (fun _ => 1) (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) σ₁) (rowsAll (S := TT)
            (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG
              (constraintRowL S n (Bprime σ ((g : ℂ) • A')))))) ≤ c₁₂ := by
      intro σ₁ _
      rw [← hrows A']
      exact hsm A' hA' _ _
    have HS := cube_term_sigma (S := TT) hG (hPF (stepYc S n mw hmw' hC k)) (hMono (stepYc S n mw hmw' hC k)) hκ
      (stepSigma0 S n mw hmw' hC hmn k) hσ₀ U' v hv hskew hadm'
      (rowsAll (S := TT) (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG
        (constraintRowL S n (Bprime σ ((g : ℂ) • A')))))
      (fun c => rowsProj_mem hG _ _) h𝔟s
      (⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k, cell (StepCubes.stepSide (oldSeq S n) n) c)
      (StepCubes.stepZeta (oldSeq S n) n k) (a0 (oldSeq S n))
      (Finset.univ : Finset (stepSigma0 S n mw hmw' hC hmn k)).toList σ'
    have hFk : F k A' = fun p =>
        DirectAction.phiBox (StepCubes.stepZeta (oldSeq S n) n k) (Quad.move U' v).U (a0 (oldSeq S n))
          (formP (⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k, cell (StepCubes.stepSide (oldSeq S n) n) c)
            (paramField hG S.mM n (stepYc S n mw hmw' hC k) (stepSigma0 S n mw hmw' hC hmn k) ωH KH ω0 K0 ωT KT
              a₃ a₅ (extendParam (stepSigma0 S n mw hmw' hC hmn k) p) (Quad.move U' v)
              (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (stepSigma0 S n mw hmw' hC hmn k))
                (rowsAll (S := TT) (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG
                  (constraintRowL S n (Bprime σ ((g : ℂ) • A'))))))).val) -
        DirectAction.phiBox (StepCubes.stepZeta (oldSeq S n) n k) (Quad.move U' v).U (a0 (oldSeq S n))
          (formP (⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k, cell (StepCubes.stepSide (oldSeq S n) n) c)
            (paramField hG S.mM n (stepYc S n mw hmw' hC k) (stepSigma0 S n mw hmw' hC hmn k) ωH KH ω0 K0 ωT KT
              a₃ a₅ (extendParam (stepSigma0 S n mw hmw' hC hmn k) p) (Quad.move U' v)
              (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (stepSigma0 S n mw hmw' hC hmn k))
                (0 : LBond (TT) → Mat))).val) := by
      funext p
      rw [hF k A' p, hUe]
    rw [hFk]
    refine HS.trans ?_
    rw [← hrows]
    rfl
  have hnear : ∀ k σ'', (fun A' => cubeT (stepSigma0 S n mw hmw' hC hmn k)
        (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := TT) S.mM n
          (stepCellsW S n mw hmw' hC k : Set (Tor (ellT (TT).L (TT).mT)))
          (finT τ : Set (Tor (ellT (TT).L (TT).mT))))
        (Finset.univ : Finset (stepSigma0 S n mw hmw' hC hmn k)).toList (F k) σ'' A') =ᶠ[𝓝 0]
      (fun A' => cubeTQ (stepSigma0 S n mw hmw' hC hmn k)
        (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := TT) S.mM n
          (stepCellsW S n mw hmw' hC k : Set (Tor (ellT (TT).L (TT).mT)))
          (finT τ : Set (Tor (ellT (TT).L (TT).mT))))
        (Finset.univ : Finset (stepSigma0 S n mw hmw' hC hmn k)).toList
        (fun σ' A => cubeFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' σ.cset σ.bset rM g
          (Quad.move U' v) A) σ'' A') := fun k σ'' =>
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hρ) fun A' hA' =>
      hcube k A' (mem_ball_zero_iff.1 hA') σ''
  unfold VgQ
  rw [← hgau]
  exact Vg_congr (g : ℂ) _ _ _ _ _ _ (gaugeY S n σ g) (gaugeY S n σ g) Y A (fun k σ'' => hnear k σ'')
    (fun k σ'' => hcube k A hA σ'') (fun _ => Filter.EventuallyEq.rfl) (fun _ => rfl)

end RetainedUnit
end CoreLean
