import CoreLean.UnitLatticeIVForm

/-! # The proof of `thm:unit-lattice`(iv)(a): the hypotheses of the covariance at the pairs of (iii)

`GamV_gauge_of` holds under the conditions on the averages of the configuration at which the operators are taken
(`GaugeCovHyp`, `QGood1` at the bonds of the layers, `SecondCovHyp`) and the goodness of the transports of `V^{(n)}`
from the centres of the blocks of `Γ_{n+1}`. At the pairs of (iii):
* `secondCovHyp_of_QGood1`: the cone family of `SecondCovHyp` is the family of the bonds at which `QGood1` holds; it is
  closed by the recursion of `QGood1`, its transports are good at both ends, and `(1/i)log𝓜` is analytic at `0` there
  (`relLog_analyticAt`);
* `pair_goodAt_centres`: at a centre `c₋` of a block of `Γ_{n+1}`, `V^{(n)} = Mⁿ(e^{ia₀A'}U)` is `e^{iX}Mⁿ(U)` on the
  bonds of the block (`step_decomp`), `Mⁿ(U)` is a local `G`-field with small plaquettes on the two blocks of the bond
  `(c₋, e₀)` (`step_box_regular`), and `core_good` gives the goodness at `e^{iX}gExt(Mⁿ(U))`, which agrees with `V^{(n)}`
  on the bonds of the block (`goodAt_local`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RelativeAverage

variable {N : ℕ} [NeZero N] {S : SeqDom}

/-- **`SecondCovHyp` from `QGood1` at the bonds of the layers**: the family `{b | QGood1 V l b}` is closed under the
passage to the bonds of the averaging boxes (the recursion of `QGood1`), contains the bonds of the layers, and at its
bonds the transports are good at both ends and the loops good, so that `(1/i)log𝓜` is analytic at `0`. -/
def secondCovHyp_of_QGood1 (V : Config N (SequenceAverages.N0 S))
    (hg : ∀ c : LBond S, SFCov.QGood1 (hS S) S.mT S.k V c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1)) :
    SecondCovHyp V where
  Fam l := {b | SFCov.QGood1 (hS S) S.mT S.k V l b.1 b.2}
  closed := fun _ _ _ _ hy ρ z h1 h2 => hy.2.2.2 ρ z ⟨h1, h2⟩
  layers := fun c => hg c
  good := fun _ _ _ _ hy => ⟨hy.1, hy.2.1⟩
  an := fun _ _ _ _ hy => relLog_analyticAt hy.1 hy.2.1 hy.2.2.1

end WalkLocal

namespace RetainedUnit

open Lattices SeqDom SequenceAverages MultiscaleAverages LatticePaths RelativeAverage RegularAverages
  RetainedGauge AxialReference

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The transports of `V^{(n)}` from the centres of the blocks of `Γ_{n+1}` are good at the pairs of (iii)**: for `U`
regular with `α₀`, a pair of `PairDomain` with `a`, both small, and `y` a site of `T^{(n+1)}` at a point of `Γ_{n+1}`,
`Mⁿ(e^{ia₀A'}U)` is good at `c₋ = up y`. The bond `(y, e₀)` lies in `𝖼(𝒪)` since `Γ_{n+1} ⊆ Ω_{n+1}`; on the two blocks
of this bond `Mⁿ(U)` is a local `G`-field with plaquettes at most `2α₀` (`step_box_regular`), and so is its
`G`-extension (`gExt`); on the bonds of the two blocks `V^{(n)} = e^{iX}Mⁿ(U)` with `‖X‖ ≤ C·2a` (`step_decomp`,
`blockN_inBc_omega`); `core_good` gives the goodness of `e^{iX}gExt(Mⁿ(U))` at `c₋`, and this configuration agrees with
`V^{(n)}` on the bonds of the block of `c₋` (`goodAt_local`). -/
theorem pair_goodAt_centres [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats) (hN : 1 ≤ N)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ}, n < S.k → 4 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ {U : Config N (SequenceAverages.N0 S)} {α₀ : ℝ}, RetainedGauge.RegularField S hG U α₀ → 0 ≤ α₀ → α₀ ≤ c →
      ∀ {a : ℝ} {p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)},
      p ∈ PairDomain hG (oldSeq S n) U a → a ≤ c →
      ∀ y : Site (nn (hS S) S.mT S.k (n + 1)), levelPoint S (n + 1) y ∈ S.Γ (n + 1) →
        GoodAt (Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) n)
          (up (hS S) S.mT S.k n y) (hS S) := by
  obtain ⟨ε, hε, hReg⟩ := RetainedRegionalRegularAverages.retained_regional_regular_averages G hGc h hh
  obtain ⟨cd, C, hcd, hC, hDec⟩ := step_decomp hG hGc hN h hh
  obtain ⟨cg, hcg, hcore⟩ := core_good (N := N) h 0
  have hL := Lr_pos h
  refine ⟨min (min (ε / Lr h ^ 2) (cg / 2)) (min (cd / 3) (cg / (2 * (C + 1)))),
    lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)), ?_⟩
  intro S hSh n hn hRM U α₀ hU hα₀ hα₀c a p hp hac y hy
  subst hSh
  have hLS : (S.L : ℝ) = Lr (hS S) := by simp only [Lr]; exact_mod_cast L_eq S
  have c1 : α₀ ≤ ε / Lr (hS S) ^ 2 := hα₀c.trans ((min_le_left _ _).trans (min_le_left _ _))
  have c2 : α₀ ≤ cg / 2 := hα₀c.trans ((min_le_left _ _).trans (min_le_right _ _))
  have c4 : α₀ ≤ cd / 3 := hα₀c.trans ((min_le_right _ _).trans (min_le_left _ _))
  have c4' : a ≤ cd / 3 := hac.trans ((min_le_right _ _).trans (min_le_left _ _))
  have c5 : a ≤ cg / (2 * (C + 1)) := hac.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ha : 0 ≤ a := (mul_nonneg (WalkLocal.vectorBlockSpacing_pos _ 0).le (norm_nonneg _)).trans (hp.2 0 0).1.le
  have hαε : (S.L : ℝ) ^ 2 * α₀ ≤ ε := by
    rw [hLS]; have := (le_div_iff₀ (by positivity)).1 c1; linarith
  have hsm : α₀ / 10 + 2 * a < cd := by linarith
  have hX : C * (2 * a) ≤ cg := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (C + 1))).1 c5
    nlinarith [mul_nonneg hC ha]
  -- the bond `(y, e₀)` lies in `𝖼(𝒪)`
  have hO : levelPoint S (n + 1) y ∈ S.Ω (n + 1) := hy.1.1
  have hc : ((0 : Fin 4), y) ∈ cO S n := Or.inl hO
  obtain ⟨hLoc, hP⟩ := step_box_regular S hG U hReg hU hα₀ hαε hRM hn y 0 (Or.inl hO)
  -- the plaquettes of the `G`-extension on the two blocks
  have hP' : ∀ μ' ν x, PlaqIn (boxR (up (hS S) S.mT S.k n y) (loD (hS S)) (hiD (hS S) 0 0)) μ' ν x →
      hs (((plaq (gExt G (RetainedGauge.averaged S U n)) μ' ν x : GLN) : Mat) - 1) ≤ 2 * α₀ := by
    have hBoxEq : boxR (up (hS S) S.mT S.k n y) (loD (hS S)) (hiD (hS S) 0 0) =
        RetainedAxialSmallness.twoBlocks (up (hS S) S.mT S.k n y) (hS S) 0 := by
      unfold RetainedAxialSmallness.twoBlocks loD loB hiD hiB
      simp only [or_self]
    rw [hBoxEq]
    intro μ' ν x ⟨m1, m2, m3, m4⟩
    have m4' : x + unit _ ν + unit _ μ' ∈ RetainedAxialSmallness.twoBlocks (up (hS S) S.mT S.k n y) (hS S) 0 := by
      rwa [add_right_comm]
    rw [SmallPlaquettes.plaq_congr (gExt G _) _ μ' ν x (gExt_eq (localGauge_pos hLoc m1 m2))
      (gExt_eq (localGauge_pos hLoc m2 m4)) (gExt_eq (localGauge_pos hLoc m3 m4'))
      (gExt_eq (localGauge_pos hLoc m1 m3))]
    exact hP μ' ν x ⟨m1, m2, m3, m4⟩
  have hn4 : 4 * hS S + 4 ≤ nn (hS S) S.mT S.k n := four_h_le_nn S hn
  -- the exponent of `step_decomp` on the bonds of the box
  have hXb : ∀ ρ z, BoxBond (up (hS S) S.mT S.k n y) (hS S) 0 ρ z →
      ‖ulfX S n U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1) ρ z‖ ≤ C * (2 * a) := fun ρ z hz =>
    (hDec S rfl hn hU hα₀ hp hsm ρ z (blockN_inBc_omega S hn hRM hc hz.1)
      (blockN_inBc_omega S hn hRM hc hz.2)).2.1
  have hg := (hcore (gExt G (RetainedGauge.averaged S U n)) (gExt_isG G _).gauge hn4 (up (hS S) S.mT S.k n y)
    (2 * α₀) (C * (2 * a)) (by positivity) (by positivity) (by linarith) hX hP'
    (ulfX S n U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) hXb).1
  refine (goodAt_local (by omega) fun ν z hz hz' => ?_).1 hg
  -- on the bonds of the block of `c₋`, `e^{iX}gExt(Mⁿ(U)) = Mⁿ(e^{ia₀A'}U)`
  have m1 := mem_twoBlocks (μ := 0) (Or.inl hz)
  have m2 := mem_twoBlocks (μ := 0) (Or.inl hz')
  have hdec := (hDec S rfl hn hU hα₀ hp hsm ν z (blockN_inBc_omega S hn hRM hc (Or.inl hz))
    (blockN_inBc_omega S hn hRM hc (Or.inl hz'))).1
  rw [hdec]
  show expU (Complex.I • _) * gExt G (RetainedGauge.averaged S U n) ν z = _
  rw [gExt_eq (localGauge_pos hLoc m1 m2)]
  rfl

/-- **The averages at the pairs of (iii) are good**: with the reblock of `pair_landau_kernels` to the block size `L^{m₁}`
of `lem:plaquette-fields`, at a regular `U` with `Mα₀ ≤ a' ≤ a` and a pair of `PairDomain` with `a'`, the configuration
`e^{i truncD(a₀A')}U` satisfies `QGood` at the points of `𝐁` (`Wf_analyticAt_and_good_of_wide_regular`) and `QGood1` at
the bonds of the layers (`Qseq_analyticAt_and_good_of_wide_regular`), both applied at the reblock, whose points of `𝐁`,
bonds of the layers, and truncation are those of `oldSeq S n`; the regularity at the reblock and the covariant field
bounds are those of `pair_landau_kernels` (`retained_plaquette_fields`, `regCov_of_pairDomain`). -/
theorem pair_average_good [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) :
    ∃ (M₁ R₁ : ℕ) (ϱ a : ℝ), 0 < a ∧
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → M₁ ≤ S.L ^ S.mM →
      6 * S.L * R₁ * M₁ ≤ S.R * S.L ^ S.mM → ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)), (oldSeq S n).IsWide ΩD →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 < α₀ → RetainedGauge.RegularField S hG U α₀ →
    ∀ {a' : ℝ}, ((S.L ^ S.mM : ℕ) : ℝ) * α₀ ≤ a' → a' ≤ a →
    ∀ p ∈ PairDomain hG (oldSeq S n) U a',
      (∀ y : SequenceIndex.BPt (oldSeq S n), SFCov.QGood (hS S) S.mT S.k
        (AverageHolo.moveC U (SFBounds.truncD (oldSeq S n) ((oldSeq S n).ef ⁻¹' ΩD)
          (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1))) y.1.1 (crd S y.1.1 y.1.2)) ∧
      (∀ c : SequenceIndex.LBond (oldSeq S n), SFCov.QGood1 (hS S) S.mT S.k
        (AverageHolo.moveC U (SFBounds.truncD (oldSeq S n) ((oldSeq S n).ef ⁻¹' ΩD)
          (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1))) c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1)) := by
  have hL3 : 3 ≤ R₀.L := R₀.three_le_L
  obtain ⟨m₁, R₁P, ρP, cBox, BBox, -, hm₁2, h21P, hρP, hcBox, hBBox, -, hFields⟩ :=
    RetainedVariational.retained_plaquette_fields R₀ hG hGc hconn 0
  obtain ⟨c₅, B₂, a₇, B_H, C₆, a₈, B₅, -, -, -, -, -, -, -, hF⟩ := hFields
  obtain ⟨aQ, haQ, hQan⟩ := BlockFormDirichlet.LayerBump.Qseq_analyticAt_and_good_of_wide_regular G hGc R₀.L hL3
  obtain ⟨aW, haW, hWan⟩ := WalkLocal.Wf_analyticAt_and_good_of_wide_regular G hGc hconn R₀.L hL3
  set Lr' : ℝ := (R₀.L : ℝ) with hLr'
  have hLr0 : (0 : ℝ) < Lr' := by rw [hLr']; exact_mod_cast R₀.Lpos
  set Cpf : ℝ := RetainedVariational.retainedPlaquetteCoefficient R₀.L R₁P BBox with hCpf
  have hCpf1 : 1 ≤ Cpf := le_max_left _ _
  set bP : ℝ := (20 * Lr' + 3 * R₁P) * Lr' ^ m₁ * Lr' ^ 3 with hbP
  have hbP0 : 0 < bP := by rw [hbP]; positivity
  have hCQ0 : 0 < Cpf + 1 := by positivity
  refine ⟨R₀.L ^ m₁, R₁P, ρP, min (cBox / bP) (min (aQ / (Cpf + 1)) (min (aW / (Cpf + 1)) 1)),
    lt_min (div_pos hcBox hbP0) (lt_min (div_pos haQ hCQ0) (lt_min (div_pos haW hCQ0) one_pos)), ?_⟩
  intro S n hSL hMM hRM6 hϱ h10 ΩD hW U α₀ hα₀ hU a' hMα ha'a p hp
  have hLS : (S.L : ℝ) = Lr' := by rw [hLr']; exact_mod_cast hSL
  have hLpos : 0 < S.L := S.Lpos
  have hm₁M : m₁ ≤ S.mM := by
    have h1 : R₀.L ^ m₁ ≤ S.L ^ S.mM := hMM
    rw [hSL] at h1
    exact (Nat.pow_le_pow_iff_right (by omega)).1 h1
  have hRMm : 6 * S.L * R₁P * S.L ^ m₁ ≤ S.R * S.L ^ S.mM := by
    rw [hSL] at hRM6 ⊢; exact hRM6
  have hRm : R₁P * S.L ^ m₁ ≤ S.R * S.L ^ S.mM :=
    le_trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))) hRMm
  have h10' : 10 * S.L ^ m₁ < S.L ^ S.mT :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right hLpos hm₁M)) h10
  have hWR := (isWide_reblock (oldSeq S n) m₁ hm₁M (WalkLocal.retained_base_cells (S := oldSeq S n) hm₁M) ΩD).2 hW
  have hUold := regularField_oldSeq hG S n hU
  -- the numerics of the smallness
  have hM1 : (1 : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ hLpos
  have hα₀a : α₀ ≤ a' := le_trans (le_mul_of_one_le_left hα₀.le hM1) hMα
  have hLmα : (S.L : ℝ) ^ m₁ * α₀ ≤ a' := by
    have : (S.L : ℝ) ^ m₁ ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by
      push_cast; exact pow_le_pow_right₀ (by exact_mod_cast hLpos) hm₁M
    exact le_trans (mul_le_mul_of_nonneg_right this hα₀.le) hMα
  have ha'0 : 0 ≤ a' := hα₀.le.trans hα₀a
  have hab : a' ≤ cBox / bP := ha'a.trans (min_le_left _ _)
  set α' : ℝ := Cpf * α₀ with hα'
  have hα'0 : 0 ≤ α' := by positivity
  have hbox : bP * α₀ ≤ cBox := by
    have := (le_div_iff₀ hbP0).1 (hα₀a.trans hab); linarith
  -- the reblock regularity (`lem:plaquette-fields`)
  have hFapp := hF (oldSeq S n) hSL hm₁M (by
      refine max_le hϱ ?_
      have hc : ((6 * S.L * R₁P * S.L ^ m₁ : ℕ) : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hRMm
      push_cast at hc
      rw [hLS] at hc
      have e : (((oldSeq S n).R * (oldSeq S n).L ^ (oldSeq S n).mM : ℕ) : ℝ) = (S.R : ℝ) * Lr' ^ S.mM := by
        push_cast; rw [← hLS]; rfl
      rw [e]; linarith) h10'
  obtain ⟨-, hFU, -⟩ := hFapp
  have hRW0 := (hFU U α₀ hα₀ hUold hbox).1 _ le_rfl
  have transport : ∀ {R R' : SeqDom} (e : R = R') (V : Config N (SequenceAverages.N0 R)),
      R.toDomSeq.RegWide G m₁ V (Cpf * α₀) Set.univ true →
      R'.toDomSeq.RegWide G m₁ (cast (congrArg (fun F => Config N (SequenceAverages.N0 F)) e) V) (Cpf * α₀)
        Set.univ true := by
    intro R R' e V hV; cases e; exact hV
  have hRW := transport (Lattices.SeqDom.truncate_full (WalkLocal.retainedBaseReblock (oldSeq S n) m₁ hm₁M
    (WalkLocal.retained_base_cells (S := oldSeq S n) hm₁M))) U hRW0
  have hcU : cast (congrArg (fun F => Config N (SequenceAverages.N0 F))
      (Lattices.SeqDom.truncate_full (WalkLocal.retainedBaseReblock (oldSeq S n) m₁ hm₁M
        (WalkLocal.retained_base_cells (S := oldSeq S n) hm₁M)))) U = U := cast_eq _ _
  rw [hcU] at hRW
  have hReg : (WalkLocal.retainedBaseReblock (oldSeq S n) m₁ hm₁M
      (WalkLocal.retained_base_cells (S := oldSeq S n) hm₁M)).toDomSeq.RegWide G m₁ U α' Set.univ :=
    fun j hj c s hc hZ => by
      obtain ⟨u, A, h1, h2, h3, -⟩ := hRW j hj c s hc hZ
      exact ⟨u, A, h1, h2, h3, fun h' => by cases h'⟩
  have hcov := regCov_of_pairDomain hG S n hp
  have hR21 : 21 * (WalkLocal.retainedBaseReblock (oldSeq S n) m₁ hm₁M
      (WalkLocal.retained_base_cells (S := oldSeq S n) hm₁M)).L ≤ (WalkLocal.retainedBaseReblock (oldSeq S n) m₁
        hm₁M (WalkLocal.retained_base_cells (S := oldSeq S n) hm₁M)).R := by
    show 21 * S.L ≤ S.R * S.L ^ (S.mM - m₁)
    have hLpos' : 0 < S.L ^ m₁ := pow_pos S.Lpos _
    have e : S.R * S.L ^ S.mM = S.R * S.L ^ (S.mM - m₁) * S.L ^ m₁ := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hm₁M]
    have h1 : R₁P ≤ S.R * S.L ^ (S.mM - m₁) := by
      rw [e] at hRm; exact le_of_mul_le_mul_right hRm hLpos'
    have h2 : 21 * S.L ≤ R₁P := by rw [hSL]; exact h21P
    omega
  have hsmall : ∀ b : ℝ, a' ≤ b / (Cpf + 1) → (S.L : ℝ) ^ m₁ * α' + a' ≤ b := fun b hb => by
    have e1 : (S.L : ℝ) ^ m₁ * α' = Cpf * ((S.L : ℝ) ^ m₁ * α₀) := by rw [hα']; ring
    have e3 : Cpf * ((S.L : ℝ) ^ m₁ * α₀) ≤ Cpf * a' := mul_le_mul_of_nonneg_left hLmα (by positivity)
    have e4 := (le_div_iff₀ hCQ0).1 hb
    rw [e1]; nlinarith only [e3, e4]
  have hQsm := hsmall aQ (ha'a.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hWsm := hsmall aW (ha'a.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hWide := (WalkLocal.retained_landau_wide_domain_conditions (S := WalkLocal.retainedBaseReblock (oldSeq S n)
    m₁ hm₁M (WalkLocal.retained_base_cells (S := oldSeq S n) hm₁M)) ΩD hWR).1
  have hQ := hQan (WalkLocal.retainedBaseReblock (oldSeq S n) m₁ hm₁M
      (WalkLocal.retained_base_cells (S := oldSeq S n) hm₁M)) hSL hR21 (SFBounds.hn_of_mM _ hm₁2) hWide U α' hα'0
    hU.1 (fun j hj c s hc _ => hReg j hj c s hc (fun _ _ => trivial))
    (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1) a' ha'0
    ⟨fun i μ x _ h1 h2 => hcov.value i μ x trivial h1 h2,
      fun i μ ν x _ _ h1 h2 h3 h4 => hcov.difference i μ ν x trivial trivial h1 h2 h3 h4⟩ hQsm
  have hWg := hWan (WalkLocal.retainedBaseReblock (oldSeq S n) m₁ hm₁M
      (WalkLocal.retained_base_cells (S := oldSeq S n) hm₁M)) hSL hR21 (SFBounds.hn_of_mM _ hm₁2) hWide U α' hα'0
    hU.1 (fun j hj c s hc _ => hReg j hj c s hc (fun _ _ => trivial))
    (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)
    (fun μ x _ => (GaugeGroup.lieCSubmodule hG).smul_mem _ (hp.1 μ x).1) a' ha'0
    ⟨fun i μ x _ h1 h2 => hcov.value i μ x trivial h1 h2,
      fun i μ ν x _ _ h1 h2 h3 h4 => hcov.difference i μ ν x trivial trivial h1 h2 h3 h4⟩ hWsm
  refine ⟨fun y => ?_, fun c => hQ.1 c⟩
  obtain ⟨hb, hTo⟩ := SFBounds.ptOfBP_spec (WalkLocal.retainedBaseReblock (oldSeq S n) m₁ hm₁M
    (WalkLocal.retained_base_cells (S := oldSeq S n) hm₁M)) y
  rw [← hTo]
  exact (hWg.2 _ hb).1

open Classical in
/-- **`thm:unit-lattice`(iv)(a), Covariance under the gauge transformations** (core l. 7869, proof l. 7929): with the
constants of `pair_average_good` and `pair_goodAt_centres`, at the pairs of (iii), for every gauge transformation `u` of
`T^{(0)}` with values in `G`, `RRᵀ = 1`, `Γ' = RΓRᵀ` and `Γ'⁻¹ = RΓ⁻¹Rᵀ`, `R` the matrix of `B ↦ Ad_ūB`. Both kernels
are those at the truncations `e^{i truncD(a₀A')}U` and `e^{i truncD(Ad_u a₀A')}U^u = (e^{i truncD(a₀A')}U)^u`
(`GamV_truncD`, `moveC_gauge`), `Mⁿ((e^{ia₀A'}U)^u) = (Mⁿ(e^{ia₀A'}U))^ū` (`Mpow_gauge`, `levelGauge_eq`), and
`GamV_gauge_of` applies at the truncation: `GaugeCovHyp` and `QGood1` by `pair_average_good`, `SecondCovHyp` by
`secondCovHyp_of_QGood1`, the goodness of `V^{(n)}` at the centres of `Γ_{n+1}` by `pair_goodAt_centres`. -/
theorem unit_lattice_iv_gauge [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) :
    ∃ (M₁ R₁ : ℕ) (ϱ a : ℝ), 0 < a ∧
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → M₁ ≤ S.L ^ S.mM →
      6 * S.L * R₁ * M₁ ≤ S.R * S.L ^ S.mM → ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)), (oldSeq S n).IsWide ΩD →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 < α₀ → RetainedGauge.RegularField S hG U α₀ →
      ((S.L ^ S.mM : ℕ) : ℝ) * α₀ ≤ a →
    ∀ p ∈ PairDomain hG (oldSeq S n) U a,
      let W := AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)
      ∀ u : Site (SequenceAverages.N0 S) → GLN, (∀ x, u x ∈ G.carrier) →
      ∀ Λ : Set (Tor (ellT S.L S.mT)),
        let Γ := GamV hG S n ΩD W p.2 (Vq (hS S) S.mT S.k W n) Λ
        let Γ' := GamV hG S n ΩD (W.gauge u) (RelativeAverage.AdF u p.2) (Vq (hS S) S.mT S.k (W.gauge u) n) Λ
        let R := coordMat hG S n Λ Λ (RelativeAverage.AdF (levelGauge S n u))
        R * R.transpose = 1 ∧ Γ' = R * Γ * R.transpose ∧ Γ'⁻¹ = R * Γ⁻¹ * R.transpose := by
  obtain ⟨M₁A, R₁A, ϱA, aA, haA, hA⟩ := pair_average_good hG hGc hconn R₀
  have hh : 1 ≤ hS R₀ := by have := R₀.three_le_L; have := L_eq R₀; omega
  obtain ⟨cg, hcg, hgoodC⟩ := pair_goodAt_centres hG hGc hN (hS R₀) hh
  refine ⟨max M₁A (R₀.L ^ 2), max R₁A 1, ϱA, min aA cg, lt_min haA hcg, ?_⟩
  intro S n hSL hn hMM hRM6 hϱ h10 ΩD hW U α₀ hα₀ hU hMα p hp W u huG Λ Γ Γ' R
  -- the numerics of the step
  have hLpos : 0 < S.L := S.Lpos
  have hL3 : 3 ≤ S.L := S.three_le_L
  have hM1A : M₁A ≤ S.L ^ S.mM := (le_max_left _ _).trans hMM
  have hM2 : S.L ^ 2 ≤ S.L ^ S.mM := by rw [hSL]; exact (le_max_right _ _).trans (hSL ▸ hMM)
  have hm : 2 ≤ S.mM := (Nat.pow_le_pow_iff_right (by omega)).1 hM2
  have hMpos : 1 ≤ max M₁A (R₀.L ^ 2) := le_trans (Nat.one_le_pow _ _ R₀.Lpos) (le_max_right _ _)
  have hRM6A : 6 * S.L * R₁A * M₁A ≤ S.R * S.L ^ S.mM :=
    le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_max_left _ _)) (le_max_left _ _)) hRM6
  have hRM4 : 4 * S.L ≤ S.R * S.L ^ S.mM := by
    have : 6 * S.L * 1 * 1 ≤ 6 * S.L * max R₁A 1 * max M₁A (R₀.L ^ 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_max_right _ _)) hMpos
    omega
  have hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have : 2 * S.L ≤ S.R * S.L ^ S.mM := by omega
    exact_mod_cast this
  have hM1 : (1 : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ hLpos
  have hα₀a : α₀ ≤ min aA cg := le_trans (le_mul_of_one_le_left hα₀.le hM1) hMα
  have hhS : hS S = hS R₀ := by simp only [hS, hSL]
  -- the hypotheses of the covariance at the truncation of the pair
  obtain ⟨hQG, hQG1⟩ := hA S n hSL hM1A hRM6A hϱ h10 ΩD hW U α₀ hα₀ hU hMα (min_le_left _ _) p hp
  have hgood := hgoodC S hhS hn hRM4 hU hα₀.le (hα₀a.trans (min_le_right _ _)) hp (min_le_right _ _)
  have hnl := SFBounds.hn_of_mM (oldSeq S n) hm
  have hn' : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := by
    have h4 : 4 * hS S + 4 ≤ nn (hS S) S.mT S.k n := hnl n
    omega
  have hu : WalkLocal.GaugeCovHyp (S := oldSeq S n) G (AverageHolo.moveC U (SFBounds.truncD (oldSeq S n)
      ((oldSeq S n).ef ⁻¹' ΩD) (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1))) u :=
    { mem := fun x => AverageHolo.carrier_le_complexified G hGc hconn (huG x)
      norm := fun x Z => by
        rw [SupportCont.opNorm_Ad_unitary (G.unitary _ (huG x))]
        linarith [norm_nonneg Z]
      good := hQG }
  have huG' : ∀ x, (u x)⁻¹ ∈ G.complexified := fun x =>
    AverageHolo.carrier_le_complexified G hGc hconn (G.carrier.inv_mem (huG x))
  have hR : coordMat hG S n Λ Λ (RelativeAverage.AdF (levelGauge S n u)) *
      (coordMat hG S n Λ Λ (RelativeAverage.AdF (levelGauge S n u))).transpose = 1 :=
    coordMat_AdF_orthogonal hG S n Λ (levelGauge S n u) fun z => huG _
  -- the configurations: `X = a₀A'`, the truncation, the transformed configuration and its averages
  have e1 : (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)).gauge u =
      AverageHolo.moveC (U.gauge u) (RelativeAverage.AdF u (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) :=
    (RelativeAverage.moveC_gauge U u _).symm
  have e2 : Vq (hS S) S.mT S.k ((AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)).gauge u) n =
      (Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) n).gauge
        (levelGauge S n u) := by
    rw [levelGauge_eq S hn.le u]
    exact SFCov.Mpow_gauge (hS S) S.mT S.k _ u n hn.le
  have e5 : SFBounds.truncD (oldSeq S n) ((oldSeq S n).ef ⁻¹' ΩD)
      (RelativeAverage.AdF u (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) =
      RelativeAverage.AdF u (SFBounds.truncD (oldSeq S n) ((oldSeq S n).ef ⁻¹' ΩD)
        (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) := by
    funext μ x
    by_cases hx : x ∈ SFBounds.nearD (oldSeq S n) ((oldSeq S n).ef ⁻¹' ΩD)
    · rw [SFBounds.truncD_of_mem hx]
      show _ = Ad (u x) (SFBounds.truncD (oldSeq S n) ((oldSeq S n).ef ⁻¹' ΩD)
        (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1) μ x)
      rw [SFBounds.truncD_of_mem hx]
      rfl
    · rw [SFBounds.truncD_of_not_mem hx]
      show _ = Ad (u x) (SFBounds.truncD (oldSeq S n) ((oldSeq S n).ef ⁻¹' ΩD)
        (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1) μ x)
      rw [SFBounds.truncD_of_not_mem hx]
      simp [Ad]
  have e6 : AverageHolo.moveC (U.gauge u) (SFBounds.truncD (oldSeq S n) ((oldSeq S n).ef ⁻¹' ΩD)
      (RelativeAverage.AdF u (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1))) =
      (AverageHolo.moveC U (SFBounds.truncD (oldSeq S n) ((oldSeq S n).ef ⁻¹' ΩD)
        (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1))).gauge u := by
    rw [e5]
    exact RelativeAverage.moveC_gauge U u _
  have e3 := GamV_truncD hG S n ΩD hW hm hRM2 (U.gauge u)
    (RelativeAverage.AdF u (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) (RelativeAverage.AdF u p.2)
    ((Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) n).gauge
      (levelGauge S n u)) Λ
  have e4 := GamV_truncD hG S n ΩD hW hm hRM2 U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1) p.2
    (Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) n) Λ
  have e7 := GamV_gauge_of hG S n hn.le ΩD (u := u) huG hu huG' hnl hQG1
    (WalkLocal.secondCovHyp_of_QGood1 _ hQG1) p.2 hn' hgood Λ
  have hΓ' : GamV hG S n ΩD ((AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)).gauge u)
      (RelativeAverage.AdF u p.2)
      (Vq (hS S) S.mT S.k ((AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)).gauge u) n) Λ =
      coordMat hG S n Λ Λ (RelativeAverage.AdF (levelGauge S n u)) *
        GamV hG S n ΩD (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) p.2
          (Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) n) Λ *
        (coordMat hG S n Λ Λ (RelativeAverage.AdF (levelGauge S n u))).transpose := by
    calc _ = GamV hG S n ΩD ((AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)).gauge u)
          (RelativeAverage.AdF u p.2)
          ((Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) n).gauge
            (levelGauge S n u)) Λ :=
          congrArg (fun V' : Config N (nn (hS S) S.mT S.k n) => GamV hG S n ΩD
            ((AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)).gauge u)
            (RelativeAverage.AdF u p.2) V' Λ) e2
      _ = GamV hG S n ΩD
          (AverageHolo.moveC (U.gauge u) (RelativeAverage.AdF u (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)))
          (RelativeAverage.AdF u p.2)
          ((Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) n).gauge
            (levelGauge S n u)) Λ :=
          congrArg (fun W' : Config N (SequenceAverages.N0 (oldSeq S n)) => GamV hG S n ΩD W'
            (RelativeAverage.AdF u p.2)
            ((Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) n).gauge
              (levelGauge S n u)) Λ) e1
      _ = GamV hG S n ΩD
          (AverageHolo.moveC (U.gauge u) (SFBounds.truncD (oldSeq S n) ((oldSeq S n).ef ⁻¹' ΩD)
            (RelativeAverage.AdF u (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1))))
          (RelativeAverage.AdF u p.2)
          ((Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) n).gauge
            (levelGauge S n u)) Λ := e3
      _ = GamV hG S n ΩD
          ((AverageHolo.moveC U (SFBounds.truncD (oldSeq S n) ((oldSeq S n).ef ⁻¹' ΩD)
            (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1))).gauge u)
          (RelativeAverage.AdF u p.2)
          ((Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) n).gauge
            (levelGauge S n u)) Λ :=
          congrArg (fun W' : Config N (SequenceAverages.N0 (oldSeq S n)) => GamV hG S n ΩD W'
            (RelativeAverage.AdF u p.2)
            ((Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) n).gauge
              (levelGauge S n u)) Λ) e6
      _ = coordMat hG S n Λ Λ (RelativeAverage.AdF (levelGauge S n u)) *
          GamV hG S n ΩD (AverageHolo.moveC U (SFBounds.truncD (oldSeq S n) ((oldSeq S n).ef ⁻¹' ΩD)
            (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1))) p.2
            (Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • p.1)) n) Λ *
          (coordMat hG S n Λ Λ (RelativeAverage.AdF (levelGauge S n u))).transpose := e7
      _ = _ := congrArg (fun M => coordMat hG S n Λ Λ (RelativeAverage.AdF (levelGauge S n u)) * M *
          (coordMat hG S n Λ Λ (RelativeAverage.AdF (levelGauge S n u))).transpose) e4.symm
  exact ⟨hR, hΓ', (congrArg Inv.inv hΓ').trans (inv_conj_orthogonal _ _ hR)⟩

end RetainedUnit

end CoreLean

end
