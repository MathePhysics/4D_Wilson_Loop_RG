module

public import CoreLean.WilsonLoop.Core.CurrentRemainderOn
public import CoreLean.WilsonLoop.Core.EvaluationPairs
public import CoreLean.WilsonLoop.Core.ExplicitChangeField
public import CoreLean.WilsonLoop.Core.ExplicitRestrict
public import CoreLean.WilsonLoop.Core.GluedFamilyPair
public import CoreLean.WilsonLoop.Core.ReferenceFieldLemmas
public import CoreLean.WilsonLoop.Core.ProductForm
public import CoreLean.WilsonLoop.Core.SequenceLayers
public import CoreLean.WilsonLoop.Core.TreatedCoupling
public import CoreLean.WilsonLoop.Core.TwoMovesCurl
public import CoreLean.WilsonLoop.Lattice.CurrentLie

/-!
# The real centre over itself

Core `prop:third-inside`, second identity of `eq:third-inside`, and
`prop:membership-chain`(c). The change of covariant differences leaves the
current fixed. The subsequent change of current goes entirely into the third
form of (E4).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField RetainedVariational
  PairConcrete LatticePaths RetainedGauge Transports GridMaps PairTerms Blocks LatticeKappa
  SpaceStability

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem}
  {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R] {D : DomainSeq C.toScales C.eM he R}
  {Ω : ℕ → Finset (Site C.size)} {j : ℕ} {X : Finset (Site C.size)}
  {β CJ : ℝ} {d ρ₀ ρ₁ : ℕ → ℝ}
  {U V : GField G C.size} {H : Form1 N C.size} {F : SecondEntryForms N C.size}

/-- The current estimate in `eq:third-inside-bounds` uses the star of one bond. -/
private theorem innerCurrentBound (hG : G.LieInput) (hGc : G.carrier ≤ G.complexified)
    (hH : ∀ μ x, H μ x ∈ G.lie) {i : ℕ} {x : Site C.size} {μ : Fin 4}
    (hb : (μ, x) ∈ innerBondsIn X) {q : ℝ} (hq : 0 ≤ q) (hsmall : 2 * q ≤ 1 / (48 * Real.sqrt N))
    (hu : ∀ y ∈ X, dinf x y ≤ 1 → comparisonFieldSize U H (C.spacing i) y ≤ q)
    (hp : ∀ ν, ν ≠ μ → ∀ y, plaqCorners y ν μ ⊆ X → dinf x y ≤ 1 →
      hs ((plaq U.toConfig ν μ y : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
        (1 / 512 / Real.sqrt N) * (C.spacing 0 / C.spacing i) ^ 2) :
    C.spacing i ^ 3 * ‖current (C.spacing 0 : ℂ) hG
        (expMul (C.spacing 0 : ℂ) H U.toConfig) μ x -
      current (C.spacing 0 : ℂ) hG U.toConfig μ x‖ ≤ (1 + 512 * N) * q := by
  have hN := NeZero.pos N
  have hn : 0 < Real.sqrt N := by positivity
  have hstar {ν : Fin 4} (hν : ν ≠ μ) {y : Site C.size}
      (hy : y ∈ ({x, x - unit _ ν} : Finset _)) : plaqCorners y ν μ ⊆ X ∧ dinf x y ≤ 1 := by
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact ⟨(mem_innerBondsIn.1 hb ν hν).1, by simp⟩
    · rw [Finset.mem_singleton.1 hy, dinf_comm]
      exact ⟨(mem_innerBondsIn.1 hb ν hν).2, dinf_sub_unit _ _⟩
  have hunit (ν : Fin 4) (hν : ν ≠ μ) (y : Site C.size)
      (hy : y ∈ ({x, x - unit _ ν} : Finset _)) : unitNorm U.toConfig H (C.spacing i) y ≤ q :=
    (unitNorm_le_comparisonFieldSize U H (C.spacing_pos _).le _).trans
      (hu y (plaqCorners_subset_iff.1 (hstar hν hy).1).1 (hstar hν hy).2)
  have h₀ := C.spacing_pos 0
  have ha := C.spacing_pos i
  have hle := C.spacing_monotone (Nat.zero_le i)
  have hq' := (le_trans (by linarith only [hq] : q ≤ 2 * q) hsmall)
  have ht : 1 / 512 / Real.sqrt N ≤ 1 / (48 * Real.sqrt N) := by field_simp; norm_num
  have h48 : 1 / (48 * Real.sqrt N) ≤ 1 / 48 :=
    one_div_le_one_div_of_le (by norm_num)
      (le_mul_of_one_le_right (by norm_num) (Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)))
  have hn₀ : ‖(C.spacing 0 : ℂ)‖ = C.spacing 0 := by
    rw [Complex.norm_real, Real.norm_of_nonneg h₀.le]
  have hv {μ : Fin 4} {y} (h : unitNorm U.toConfig H (C.spacing i) y ≤ q) :
      ‖H μ y‖ ≤ q / C.spacing i :=
    (le_div_iff₀' ha).2 ((mul_norm_le_unitNorm ha.le μ).trans h)
  have hw {μ ν : Fin 4} {y} (h : unitNorm U.toConfig H (C.spacing i) y ≤ q) :
      ‖H μ (y + unit _ ν)‖ ≤ q / C.spacing i :=
    (le_div_iff₀' ha).2 ((mul_norm_add_unit_le U.isGField_toConfig hle ν μ).trans h)
  have hd {μ ν : Fin 4} {y} (h : unitNorm U.toConfig H (C.spacing i) y ≤ q) :
      ‖Dfw (C.spacing 0 : ℂ) U.toConfig μ (H ν) y‖ ≤ q / C.spacing i ^ 2 :=
    (le_div_iff₀' (pow_pos ha 2)).2 ((sq_mul_norm_gradU_le_unitNorm ha.le (μ,ν)).trans h)
  have had {g : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hg : g ∈ G.carrier) (Z : Matrix (Fin N) (Fin N) ℂ) :
      ‖Ad g Z‖ ≤ 2 * ‖Z‖ := by
    rw [G.opNorm_Ad hg]
    exact le_mul_of_one_le_left (norm_nonneg _) (by norm_num)
  have hdiv := (div_le_one ha).2 hle
  have key := norm_currentRemainder_le_on (U := U.toConfig) (A := H)
    (a := (C.spacing 0 : ℂ)) hG (Complex.ofReal_ne_zero.2 h₀.ne')
    (fun _ _ ↦ hGc (U.isGField_toConfig _ _)) (fun b _ ↦ (G.mem_lie_iff.1 (hH b.1 b.2)).1) hb
    (m₀ := q / C.spacing i) (m₁ := q / C.spacing i ^ 2)
    (h := 1 / 512 / Real.sqrt N * (C.spacing 0 / C.spacing i) ^ 2)
    (by positivity) (by positivity)
    ((mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hdiv)).trans ht)
    (by
      rw [hn₀, mul_div_assoc', div_le_iff₀ ha, mul_comm]
      exact mul_le_mul hq' hle h₀.le (by positivity))
    (fun ν hν y hy ↦ hp ν hν y (hstar hν hy).1 (hstar hν hy).2)
    (fun ν hν y hy ↦ ⟨hv (hunit ν hν y hy), hv (hunit ν hν y hy),
      hw (hunit ν hν y hy), hw (hunit ν hν y hy)⟩)
    (fun _ _ _ _ Z ↦ ⟨had (U.isGField_toConfig _ _) Z, had (U.isGField_toConfig _ _) Z⟩)
    (fun _ _ Z ↦ had (WalkFamilies.val_mem_G G U.isGField_toConfig _) Z)
    (fun ν hν y hy ↦ ⟨hd (hunit ν hν y hy), hd (hunit ν hν y hy)⟩)
    (fun ν hν ↦ hd (hunit ν hν _ (by simp)))
  rw [hn₀] at key
  have hrem : C.spacing i ^ 3 * ‖currentRemainder (C.spacing 0 : ℂ) hG U.toConfig H μ x‖ ≤
      512 * N * q := by
    refine (mul_le_mul_of_nonneg_left key (pow_pos ha 3).le).trans ?_
    calc
      _ = 512 * N * ((q + C.spacing 0 / C.spacing i * q) *
          (q + 1 / 512 / Real.sqrt N) + q ^ 3) := by
        field_simp
      _ ≤ 512 * N * ((q + 1 * q) * (1 / 48 + 1 / 48) + q * (1 / 48) ^ 2) := by
        have hq₁ := hq'.trans h48
        have ht₁ := ht.trans h48
        rw [show q ^ 3 = q * q ^ 2 by ring]
        gcongr
      _ ≤ _ := by gcongr; linarith only [hq]
  rw [← dStarD_add_currentRemainder, add_mul, one_mul]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_pos ha 3).le).trans ?_
  rw [mul_add]
  refine add_le_add ?_ hrem
  have hx := hu x (mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hb)).1 (by simp)
  refine (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun ν ↦
    Ds2 (C.spacing 0 : ℂ) U.toConfig (D1 (C.spacing 0 : ℂ) U.toConfig H) ν x) μ)
    (pow_pos ha 3).le).trans (le_trans ?_ hx)
  unfold comparisonFieldSize
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_left (by positivity))

/-- Replace the first entry by the gauge field and add the difference of the
currents to `p`. The two other forms and their moduli are unchanged. -/
private theorem innerCurrentChange {S : SeqDom} {Ω : ℕ → Set (Tor (ellT S.L S.mT))}
    {X : Set (Tor (ellT S.L S.mT))} {W U : Config N (SequenceAverages.N0 S)}
    {J J' A p : Form1 N (SequenceAverages.N0 S)} {K : Form2 N (SequenceAverages.N0 S)}
    {ψ : Form0 N (SequenceAverages.N0 S)} {d' : ℕ → ℝ}
    (hG : G.LieInput) (hGc : G.carrier ≤ G.complexified)
    (h : ExplicitConditions S G β Ω j X d ρ₀ ρ₁ CJ W J U A K ψ p)
    (hβ : 0 ≤ β) (hΩ : Ω 0 = Set.univ) (ha : ∀ i < j, Ω (i + 1) ⊆ Ω i)
    (hr₀ : ∀ i, 0 ≤ ρ₀ i) (hr₁ : ∀ i, 0 ≤ ρ₁ i) (hJ : 0 ≤ CJ)
    (hd : ∀ i, 0 ≤ d' i) (hle : ∀ i ≤ j, d i ≤ d' i)
    (hr : ∀ μ x, (J' - J) μ x ∈ G.lie)
    (hj : ∀ i x, InLayer S Ω j i x → ∀ μ, IsInteriorBond S (fineSet S X) μ x →
      sp S.L S.k i ^ 3 * ‖(J' - J) μ x‖ ≤ (d' i - d i) * (ρ₀ i / CJ)) :
    ExplicitConditions S G β Ω j X d' ρ₀ ρ₁ CJ U J' U 0 K ψ (p + (J' - J)) := by
  have l := h.mono hβ hΩ ha hle hr₀ hr₁ hJ
  refine { l with
    rep := fun μ x _ ↦ by simp
    pair_mem := fun μ x ↦ hGc (h.real_mem μ x)
    form_mem := fun _ _ _ ↦ (G.lieCSubmodule hG).zero_mem
    plaq_pair := l.plaq_real
    form_sup := fun i x _ μ _ ↦ by simpa using mul_nonneg (hd i) (hr₁ i)
    form_grad := fun i x _ μ ν _ ↦ by simpa [gradU, Dfw, Ad] using mul_nonneg (hd i) (hr₁ i)
    p_mem := fun μ x hx ↦ (G.lieCSubmodule hG).add_mem (h.p_mem μ x hx) (G.mem_lie_iff.1 (hr μ x)).1
    second := ?_
    p_sup := ?_ }
  · intro μ x hx
    simp only [Pi.add_apply, Pi.sub_apply, h.second μ x hx]
    abel
  · intro i x hx μ hb
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _)
      (pow_pos (Lattices.sp_pos (k := S.k) S.Lpos i) 3).le).trans ?_
    rw [mul_add]
    exact (add_le_add (h.p_sup i x hx μ hb) (hj i x hx μ hb)).trans_eq (by ring)

omit [NeZero N] in
/-- Read the second bound of `eq:third-inside-bounds` at a neighbouring site
in the unit of layer `i`. The linear term suffices when the unit decreases,
and the cubic term covers all four summands when it increases. -/
theorem innerCentreLayer {e R' : ℕ} {he' : e ≤ C.mT} {D' : DomainSeq C.toScales e he' R'}
    {y : Site C.size} {i h : ℕ} {b : ℝ}
    (hH : comparisonFieldSize U H (D'.spacingAt y) y ≤ b * oldLayerDecay C.L h (D'.toDomSeq.sc y)) :
    let t := C.spacing i / D'.spacingAt y
    comparisonFieldSize U H (C.spacing i) y ≤
      max t (t ^ 3) * (b * oldLayerDecay C.L h (D'.toDomSeq.sc y)) := by
  intro t
  have hp := D'.spacingAt_pos y
  have ha := C.spacing_pos i
  have h₀ : 0 ≤ t := (div_pos ha hp).le
  have h₁ : t ≤ max t (t ^ 3) := le_max_left _ _
  have h₃ : t ^ 3 ≤ max t (t ^ 3) := le_max_right _ _
  have h₂ : t ^ 2 ≤ max t (t ^ 3) := by
    rcases le_total t 1 with ht | ht
    · exact (pow_le_of_le_one h₀ ht two_ne_zero).trans h₁
    · exact (pow_le_pow_right₀ ht (by decide : 2 ≤ 3)).trans h₃
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hH (h₀.trans h₁))
  rw [show C.spacing i = t * D'.spacingAt y from (div_mul_cancel₀ _ hp.ne').symm]
  simp only [comparisonFieldSize, mul_pow, mul_add, ← mul_assoc]
  gcongr

/-- Transfer the conditions of `prop:membership-chain`(c) to the second centre of
`eq:third-inside`. The comparison bound in the unit of layer `i` is `m i * ρ₀ i`.
The neighbour condition on the radii is used only one fine step backwards. -/
theorem ZoneRep.innerCentre (hG : G.LieInput) (hGc : G.carrier ≤ G.complexified)
    (h : ZoneRep D G β Ω j X d ρ₀ ρ₁ CJ U.toConfig
      (current (C.spacing 0 : ℂ) hG U.toConfig) U.toConfig 0 F)
    (hK : ∀ x μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ X → F.K μ ν x ∈ G.lie)
    (hψ : ∀ x ∈ X, F.ψ x ∈ G.lie) (hp : ∀ b ∈ innerBondsIn X, F.p b.1 b.2 ∈ G.lie)
    (hH : ∀ μ x, H μ x ∈ G.lie) (w : Site C.size → G.carrier)
    (heq : EqOnBondsIn X V.toConfig ((expMul (C.spacing 0 : ℂ) H U.toConfig).gauge
      fun x ↦ (w x : (Matrix (Fin N) (Fin N) ℂ)ˣ)))
    (hN : 8 < SequenceAverages.N0 D.toSeqDom) (hβ : β ∈ Set.Icc 0 1)
    (hΩ : Ω 0 = Finset.univ) (ha : ∀ i < j, Ω (i + 1) ⊆ Ω i) (hj : j ≤ C.k)
    {Cα : ℝ} (hJ : 1 ≤ CJ) (hα : 1 ≤ Cα) (hr : ∀ i, ρ₀ i ≤ Cα * ρ₁ i)
    (hd : ∀ i, 0 ≤ d i) (hr₀ : ∀ i, 0 ≤ ρ₀ i) (hr₁ : ∀ i, 0 ≤ ρ₁ i)
    (hs₀ : ∀ i ≤ j, Real.sqrt N * (d i * ρ₀ i) ≤ 1 / 512)
    (hs₁ : ∀ i ≤ j, d i * ρ₁ i ≤ 1 / 64)
    (hadj : ∀ i ≤ j, ∀ x ∈ layerOf Ω j X i, ∀ k ≤ j, ∀ y ∈ layerOf Ω j X k,
      dinf x y ≤ 1 → Real.sqrt N * (d k * ρ₀ k * (C.spacing i / C.spacing k) ^ 2) ≤ 1 / 512)
    {m : ℕ → ℝ} (hm : ∀ i, 0 ≤ m i)
    (hs : ∀ i ≤ j, m i * ρ₀ i ≤ 1 / 1024 ∧
      2 * (m i * ρ₀ i) ≤ 1 / (48 * Real.sqrt N))
    (hb : ∀ i ≤ j, ∀ x ∈ layerOf Ω j X i, ∀ y ∈ X, dinf x y ≤ C.L ^ i →
      comparisonFieldSize U H (C.spacing i) y ≤ m i * ρ₀ i) :
    ∃ F₁ : SecondEntryForms N C.size,
      (∀ x μ ν, plaqCorners x μ ν ⊆ X → F₁.offDiag.K μ ν x ∈ G.lie) ∧
      (∀ x ∈ X, F₁.ψ x ∈ G.lie) ∧ (∀ b ∈ innerBondsIn X, F₁.p b.1 b.2 ∈ G.lie) ∧
      ZoneRep D G β Ω j X (fun i ↦ d i + (10 * Cα + (1 + 512 * N) * CJ) * m i)
        ρ₀ ρ₁ CJ V.toConfig (current (C.spacing 0 : ℂ) hG V.toConfig) V.toConfig 0 F₁ := by
  let u := fun x ↦ (w x : (Matrix (Fin N) (Fin N) ℂ)ˣ)
  let B := V.toConfig.gauge u⁻¹
  have hB : IsGField G B := Config.gauge_mem V.isGField_toConfig (fun x ↦ inv_mem (w x).property)
  have hBu : B.gauge u = V.toConfig := by
    simpa only [inv_inv] using Config.gauge_gauge_inv V.toConfig u⁻¹
  have hX : IsCubeUnion D.toSeqDom (((2 * 0 + 1 : ℕ) : ℝ) * a0 D.toSeqDom) (C.toTorus X) := by
    have hgrid := (D.isCubeUnion_toTorus_iff (e' := 0) (Nat.zero_le _) (X := X)).2
      (CubeGrid.isUnion_of_side_eq_one (g := C.grid 0 (Nat.zero_le _))
        (by rw [Scales.grid_side, pow_zero]) X)
    simpa only [mul_zero, zero_add, Nat.cast_one, one_mul, sp, pow_zero, a0] using! hgrid
  have hmove : EqOnBondsIn X B (expMul (C.spacing 0 : ℂ) H U.toConfig) := by
    intro b hq
    change V.toConfig.gauge u⁻¹ _ _ = _
    rw [Config.gauge, heq b hq]
    exact congrFun (congrFun (Config.gauge_gauge_inv _ u) b.1) b.2
  have hΩ' : (fun i ↦ C.toTorus (Ω i)) 0 = Set.univ :=
    (congrArg C.toScales.toTorus hΩ).trans C.toScales.toTorus_univ
  have hX' := D.ef_preimage_toTorus X
  have hsite := Site.cast_surjective D.size_eq_N0
  have hJ' := one_pos.trans_le hJ
  have hf : FieldChangeSize D.toSeqDom (fun i ↦ C.toTorus (Ω i)) j (C.toTorus X)
      (U.toConfig.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 H) (fun i _ ↦ m i * ρ₀ i) := by
    refine ⟨fun i x hi _ ↦ ⟨mul_nonneg (hm i) (hr₀ i), (hs i hi.le).1⟩, ?_, ?_⟩
    · intro i x hi hx μ y hy hxy
      obtain ⟨x, rfl⟩ := hsite x
      obtain ⟨y, rfl⟩ := hsite y
      have hxi := ((D.inLayer_toTorus_iff (D.ef_cast_mem_toTorus_iff.1 hx)).1 hi).2
      have hy' := (mem_bondsIn.1 ((cast_mem_bondsOf_fineSet_iff hX').1 hy)).1
      rw [WalkFamilies.dist_ef_eq, dinf_cast, D.a0_toSeqDom, D.sp_toSeqDom,
        C.spacing_eq_pow_mul i] at hxy
      rw [D.sp_toSeqDom, Form1.cast_apply_cast]
      exact (mul_norm_le_comparisonFieldSize U H (C.spacing_pos i).le y μ).trans
        (hb i hi.le x hxi y hy' (by exact_mod_cast le_of_mul_le_mul_right hxy (C.spacing_pos 0)))
    · intro i x hi μ ν hp
      obtain ⟨x, rfl⟩ := hsite x
      have hx := (plaqCorners_subset_iff.1 ((plaqIn_fineSet_cast_iff hX').1 hp)).1
      rw [D.sp_toSeqDom, D.aC_toSeqDom, gradU, Dfw_cast]
      exact (sq_mul_norm_gradU_le_unitNorm (C.spacing_pos i).le (μ,ν)).trans
        ((unitNorm_le_comparisonFieldSize U H (C.spacing_pos i).le x).trans
          (hb i hi.le x ((D.inLayer_toTorus_iff hx).1 hi).2 x hx (by simp)))
  have he : ∀ μ x, x ∈ bondsOf (fineSet D.toSeqDom (C.toTorus X)) μ →
      Form1.cast D.size_eq_N0 H μ x ∈ G.lie := by
    intro μ x _
    obtain ⟨x,rfl⟩ := hsite x
    rw [Form1.cast_apply_cast]
    exact hH _ _
  have hB' : IsGField G (B.cast D.size_eq_N0) := by
    intro μ x
    obtain ⟨x,rfl⟩ := hsite x
    rw [Config.cast_apply_cast]
    exact hB _ _
  have hchg := h.changeField (U' := B.cast D.size_eq_N0) (𝔢 := Form1.cast D.size_eq_N0 H)
    (ε := fun i _ ↦ m i * ρ₀ i) (m := fun i ↦ Cα * m i) hG hGc hX hN hβ.1 hβ.2 hΩ'
    (show j ≤ D.toSeqDom.k from hj)
    hs₀ hs₁ hJ' he hB' (by
      intro μ x hx
      obtain ⟨x,rfl⟩ := hsite x
      rw [D.aC_toSeqDom, ← expMul_cast, Config.cast_apply_cast, Config.cast_apply_cast]
      exact hmove (μ,x) ((cast_mem_bondsOf_fineSet_iff hX').1 hx)) hf (by
        intro i x _ _
        constructor
        · rw [mul_assoc]
          exact le_mul_of_one_le_left (mul_nonneg (hm i) (hr₀ i)) hα
        · rw [mul_comm Cα, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hr i) (hm i))
  let J := fun W : Config N C.size ↦ Form1.cast D.size_eq_N0 (current (C.spacing 0 : ℂ) hG W)
  have hJr (μ x) : (J B - J U.toConfig) μ x ∈ G.lie := by
    obtain ⟨x, rfl⟩ := hsite x
    simp only [J, Pi.sub_apply, Form1.cast_apply_cast]
    exact hG.sub_mem (current_mem_lie_of_isGField hG rfl hB _ _)
      (current_mem_lie_of_isGField hG rfl U.isGField_toConfig _ _)
  let d' := fun i ↦ d i + (10 * Cα + (1 + 512 * N) * CJ) * m i
  have hα' := one_pos.trans_le hα
  have hown := innerCurrentChange (d' := d') hG hGc hchg hβ.1 hΩ'
    (fun i hi ↦ C.toScales.toTorus_mono (ha i hi)) hr₀ hr₁ hJ'.le
    (fun i ↦ add_nonneg (hd i) (mul_nonneg (by positivity) (hm i)))
    (fun i _ ↦ by
      dsimp [d']
      rw [add_mul, ← mul_assoc]
      exact add_le_add le_rfl (le_add_of_nonneg_right (mul_nonneg (by positivity) (hm i))))
    hJr (by
      intro i x hi μ hμ
      obtain ⟨x,rfl⟩ := hsite x
      have hμ' := (isInteriorBond_fineSet_cast_iff hX').1 hμ
      have hx := (mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hμ')).1
      have hxi := ((D.inLayer_toTorus_iff hx).1 hi).2
      simp only [J, Pi.sub_apply, Form1.cast_apply_cast, D.sp_toSeqDom]
      rw [current_congr_of_eqOnBondsIn (b := (μ,x)) _ hG hmove hμ']
      refine (innerCurrentBound hG hGc hH hμ' (mul_nonneg (hm i) (hr₀ i)) (hs i hi.le).2
        (fun y hy hxy ↦ hb i hi.le x hxi y hy (hxy.trans (pow_pos C.L_pos i))) ?_).trans_eq ?_
      · intro ν hν y hp hxy
        obtain ⟨k,hk,-⟩ := exists_inLayer (Ω := fun i ↦ C.toTorus (Ω i)) (S := D.toSeqDom)
          hΩ' j (y.cast D.size_eq_N0)
        have hy := (plaqCorners_subset_iff.1 hp).1
        have hky := ((D.inLayer_toTorus_iff hy).1 hk).2
        have hl := h.plaq_real k _ hk ν μ hν ((plaqIn_fineSet_cast_iff hX').2 hp)
        rw [plaq_cast, D.a0_toSeqDom, D.sp_toSeqDom] at hl
        have hn : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
        have hl' := (le_div_iff₀' hn).2 (hadj i hi.le x hxi k hk.le y hky hxy)
        refine hl.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hl' (sq_nonneg _)))
        rw [mul_assoc (d k * ρ₀ k), ← mul_pow, mul_comm (C.spacing i / _),
          div_mul_div_cancel₀ (C.spacing_pos i).ne']
      · dsimp [d']
        field_simp
        ring)
  let u' := fun x : Site (SequenceAverages.N0 D.toSeqDom) ↦ u (x.cast D.size_eq_N0.symm)
  have hu' (x) : u' x ∈ G.carrier := (w _).property
  let F' := F.cast D.size_eq_N0
  let p := changedThirdForm D.toSeqDom (U.toConfig.cast D.size_eq_N0) (B.cast D.size_eq_N0)
    F'.K F'.ψ F'.p
  let Fg : SecondEntryForms N (SequenceAverages.N0 D.toSeqDom) :=
    ⟨AdF2 u' F'.K, AdF0 u' F'.ψ, AdF1 u' (p + (J B - J U.toConfig))⟩
  let F₁ := Fg.cast D.size_eq_N0.symm
  have hcast : F₁.cast D.size_eq_N0 = Fg := SecondEntryForms.cast_cast_symm _ _
  refine ⟨F₁, ?_⟩
  have hp' := (h.changeField_real hG hΩ' hs₁ hf he hB' (by
        intro μ x _
        obtain ⟨x,rfl⟩ := hsite x
        rw [Form1.cast_apply_cast]
        exact G.zero_mem_lie) (by
        intro μ ν x hne hx
        obtain ⟨x,rfl⟩ := hsite x
        rw [SecondEntryForms.cast_K_apply_cast]
        exact hK _ _ _ hne ((plaqIn_fineSet_cast_iff hX').1 hx)) (by
        intro x hx
        obtain ⟨x,rfl⟩ := hsite x
        rw [SecondEntryForms.cast_ψ_apply_cast]
        exact hψ _ (D.ef_cast_mem_toTorus_iff.1 hx)) (by
        intro μ x hx
        obtain ⟨x,rfl⟩ := hsite x
        rw [SecondEntryForms.cast_p_apply_cast]
        exact hp (μ,x) ((isInteriorBond_fineSet_cast_iff hX').1 hx))).2.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x μ ν hx
    by_cases hne : μ = ν
    · subst ν
      rw [SecondEntryForms.offDiag_K_self]
      exact G.zero_mem_lie
    rw [F₁.offDiag_K_of_ne hne, ← SecondEntryForms.cast_K_apply_cast D.size_eq_N0, hcast]
    apply G.Ad_mem_lie (hu' _)
    rw [show F'.K μ ν (x.cast D.size_eq_N0) = F.K μ ν x from
      SecondEntryForms.cast_K_apply_cast _ _ _ _ _]
    exact hK _ _ _ hne hx
  · intro x hx
    rw [← SecondEntryForms.cast_ψ_apply_cast D.size_eq_N0, hcast]
    apply G.Ad_mem_lie (hu' _)
    rw [show F'.ψ (x.cast D.size_eq_N0) = F.ψ x from SecondEntryForms.cast_ψ_apply_cast _ _ _]
    exact hψ _ hx
  · rintro ⟨μ,x⟩ hx
    rw [← SecondEntryForms.cast_p_apply_cast D.size_eq_N0, hcast]
    exact G.Ad_mem_lie (hu' _) (hG.add_mem _ (hp' μ _ ((isInteriorBond_fineSet_cast_iff hX').2 hx))
      _ (hJr _ _))
  · have hg := hown.gauge hGc hu'
    have huB : (B.cast D.size_eq_N0).gauge u' = V.toConfig.cast D.size_eq_N0 :=
      (Config.cast_gauge _ _ _).symm.trans (congrArg (Config.cast D.size_eq_N0) hBu)
    have hcur : AdF1 u' (J B) = J V.toConfig := by
      unfold J
      rw [Form1.cast_current, Form1.cast_current, ← current_gauge_of_mem_carrier _ hG _ hu', huB]
    have hzero : AdF1 u' 0 = Form1.cast D.size_eq_N0 (0 : Form1 N C.size) := by
      funext μ x
      obtain ⟨x,rfl⟩ := hsite x
      simp [AdF1, Ad]
    rw [huB, hcur, hzero] at hg
    unfold ZoneRep
    rw [hcast]
    exact hg

/-- The real centre with the old layer bound of `exists_thirdLink_eq_spacingMove`.
Here `E` is the sequence of the domain and `T` the old localised sequence.
The increase is expressed in terms of the comparison bound at the starting
site, including a possible change of one layer within the ball. -/
theorem ZoneRep.innerCentreOfLayers {e f R' R'' : ℕ} {he' : e ≤ C.mT} {hf : f ≤ C.mT}
    (E : DomainSeq C.toScales e he' R') (T : DomainSeq C.toScales f hf R'')
    (hE : C.L ≤ R' * C.L ^ e) (hT : C.L ≤ R'' * C.L ^ f)
    (hG : G.LieInput) (hGc : G.carrier ≤ G.complexified)
    {ρ : StepRadii} (hv : ρ.IsValid N C.L) {θb : ℝ} (hθ : θb ∈ Set.Icc 0 1)
    (h : ZoneRep D G β E.Ω j X (fun i ↦ θb * layerFactor ρ.β j i) ρ.ρ₀ ρ.ρ₁ ρ.CJ U.toConfig
      (current (C.spacing 0 : ℂ) hG U.toConfig) U.toConfig 0 F)
    (hK : ∀ x μ ν, μ ≠ ν → plaqCorners x μ ν ⊆ X → F.K μ ν x ∈ G.lie)
    (hψ : ∀ x ∈ X, F.ψ x ∈ G.lie) (hp : ∀ b ∈ innerBondsIn X, F.p b.1 b.2 ∈ G.lie)
    (hH : ∀ μ x, H μ x ∈ G.lie) (w : Site C.size → G.carrier)
    (heq : EqOnBondsIn X V.toConfig ((expMul (C.spacing 0 : ℂ) H U.toConfig).gauge
      fun x ↦ (w x : (Matrix (Fin N) (Fin N) ℂ)ˣ)))
    (hN : 8 < SequenceAverages.N0 D.toSeqDom) (hβ : β ∈ Set.Icc 0 1)
    (hj : j ≤ C.k) {l : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (hsize : ∀ x ∈ X, comparisonFieldSize U H (T.spacingAt x) x ≤
      b * oldLayerDecay C.L l (T.toDomSeq.sc x))
    {m : ℕ → ℝ} (hm : ∀ i, m i ∈ Set.Icc 0 (1 / 2))
    (hroom : ∀ i ≤ j, ∀ x ∈ layerOf E.Ω j X i, i ≤ T.toDomSeq.sc x ∧
      C.spacing i / T.spacingAt x * ((C.L : ℝ) ^ 19 * b * oldLayerDecay C.L l (T.toDomSeq.sc x)) ≤
        m i * ρ.ρ₀ i) :
    ∃ F₁ : SecondEntryForms N C.size,
      (∀ x μ ν, plaqCorners x μ ν ⊆ X → F₁.offDiag.K μ ν x ∈ G.lie) ∧
      (∀ x ∈ X, F₁.ψ x ∈ G.lie) ∧ (∀ b ∈ innerBondsIn X, F₁.p b.1 b.2 ∈ G.lie) ∧
      ZoneRep D G β E.Ω j X (fun i ↦ θb * layerFactor ρ.β j i +
        (10 * ρ.Cα + (1 + 512 * N) * ρ.CJ) * m i) ρ.ρ₀ ρ.ρ₁ ρ.CJ
        V.toConfig (current (C.spacing 0 : ℂ) hG V.toConfig) V.toConfig 0 F₁ := by
  have hn : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
  have hn' := one_pos.trans_le hn
  have hL : 1 ≤ (C.L : ℝ) := Nat.one_le_cast.2 C.L_pos
  have hβ' := hv.β_le.trans (by norm_num : (1 : ℝ) / 4 ≤ 1)
  have hd (i) := mul_nonneg hθ.1 (layerFactor_nonneg hβ' j i)
  have hd' (i) := (mul_le_of_le_one_right hθ.1 (layerFactor_le_one hv.β_nonneg j i)).trans hθ.2
  have hrad (i) : ρ.ρ₀ i + ρ.ρ₁ i ≤ 1 / (512 * Real.sqrt N) :=
    (le_mul_of_one_le_left (add_nonneg (hv.ρ₀_nonneg i) (hv.ρ₁_nonneg i))
      (one_le_pow₀ hL)).trans (hv.small i)
  have hs (i) : ρ.ρ₀ i + ρ.ρ₁ i ≤ 1 / 512 :=
    (hrad i).trans (one_div_le_one_div_of_le (by norm_num) (by linarith only [hn]))
  have hsmall (i) : Real.sqrt N * ρ.ρ₀ i ≤ 1 / 512 := by
    have hu := (le_add_of_nonneg_right (hv.ρ₁_nonneg i)).trans (hrad i)
    linarith only [(le_div_iff₀ (by positivity)).1 hu]
  refine h.innerCentre hG hGc hK hψ hp hH w heq hN hβ E.Ω_zero (fun _ _ ↦ E.Ω_anti (Nat.le_succ _))
    hj hv.one_le_CJ hv.one_le_Cα hv.ρ₀_le hd hv.ρ₀_nonneg hv.ρ₁_nonneg
    (fun i _ ↦ (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hv.ρ₀_nonneg i) (hd' i))
      hn'.le).trans (hsmall i))
    (fun i _ ↦ (mul_le_of_le_one_left (hv.ρ₁_nonneg i) (hd' i)).trans
      (by linarith only [hs i, hv.ρ₀_nonneg i])) ?_ (fun i ↦ (hm i).1) ?_ ?_
  · intro i hi x hx k hk y hy hxy
    have hsp : C.spacing i ≤ C.L * C.spacing k := by
      rcases hk.eq_or_lt with rfl | hlt
      · exact (C.spacing_monotone hi).trans (le_mul_of_one_le_left (C.spacing_pos _).le hL)
      rw [layerOf_of_lt _ _ hlt] at hy
      have heq' := E.mem_sdiff_iff_eq_sc.1 (Finset.mem_inter.1 hy).2
      rw [heq']
      exact (C.spacing_monotone (E.le_sc_of_mem_layerOf hi hx)).trans
        (E.spacingAt_le_mul_spacingAt hE (by rw [dinf_comm]; exact hxy.trans (pow_pos C.L_pos _)))
    have h₁ := (div_le_iff₀ (C.spacing_pos k)).2 hsp
    have h₂ := (mul_le_of_le_one_left (hv.ρ₀_nonneg k) (hd' k)).trans
      (le_add_of_nonneg_right (hv.ρ₁_nonneg k))
    have h₃ := mul_le_mul h₂
      (pow_le_pow_left₀ (div_pos (C.spacing_pos i) (C.spacing_pos k)).le h₁ 2)
      (sq_nonneg _) (add_nonneg (hv.ρ₀_nonneg k) (hv.ρ₁_nonneg k))
    rw [mul_comm (_ + _) _] at h₃
    linarith only [(le_div_iff₀ (by positivity)).1 (h₃.trans (hv.small k))]
  · intro i _
    have hu := mul_le_mul_of_nonneg_right (hm i).2 (hv.ρ₀_nonneg i)
    constructor
    · linarith only [hu, hs i, hv.ρ₁_nonneg i]
    · rw [le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hu hn'.le, hsmall i]
  · intro i hi x hx y hy hxy
    obtain ⟨hix, hbound⟩ := hroom i hi x hx
    have hxy' := hxy.trans (Nat.pow_le_pow_right C.L_pos hix)
    have hu := T.spacingAt_le_mul_spacingAt hT (by rw [dinf_comm]; exact hxy')
    have hyx : T.toDomSeq.sc y ≤ T.toDomSeq.sc x + 1 := by
      apply T.toDomSeq.sc_le_succ_of_dinf_le (Nat.cast_nonneg _)
      change (dinf x y : ℝ) ≤ ((R'' * C.L ^ f : ℕ) : ℝ) * (C.L : ℝ) ^ T.toDomSeq.sc x
      exact_mod_cast hxy'.trans (Nat.le_mul_of_pos_left _ (C.L_pos.trans_le hT))
    have hdcy : oldLayerDecay C.L l (T.toDomSeq.sc y) ≤
        (C.L : ℝ) ^ 16 * oldLayerDecay C.L l (T.toDomSeq.sc x) := by
      rw [oldLayerDecay, oldLayerDecay, ← div_eq_mul_inv, ← one_div,
        div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
      exact pow_le_pow_right₀ hL (by omega)
    have ha := C.spacing_pos i
    have hx' := T.spacingAt_pos x
    have hy' := T.spacingAt_pos y
    have ht := (div_le_one hx').2 (C.spacing_monotone hix)
    have hratio : C.spacing i / T.spacingAt y ≤ (C.spacing i / T.spacingAt x) * C.L := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hy' hx', mul_assoc]
      exact mul_le_mul_of_nonneg_left hu ha.le
    have hratio' : max (C.spacing i / T.spacingAt y) ((C.spacing i / T.spacingAt y) ^ 3) ≤
        C.spacing i / T.spacingAt x * (C.L : ℝ) ^ 3 := by
      refine max_le (hratio.trans (mul_le_mul_of_nonneg_left
        (le_self_pow₀ hL three_ne_zero) (by positivity))) ?_
      refine (pow_le_pow_left₀ (by positivity) hratio 3).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_of_le_one (by positivity) ht three_ne_zero)
        (by positivity)
    refine (innerCentreLayer (i := i) (D' := T) (hsize y hy)).trans (le_trans ?_ hbound)
    refine (mul_le_mul hratio' (mul_le_mul_of_nonneg_left hdcy hb)
      (mul_nonneg hb (oldLayerDecay_nonneg _ _ _)) (by positivity)).trans_eq ?_
    ring

end CoreLean.WilsonLoop
