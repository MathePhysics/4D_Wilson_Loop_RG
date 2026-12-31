module
public import CoreLean.WilsonLoop.Core.DensityStep
public import CoreLean.WilsonLoop.Core.StepWorldFrame
public import CoreLean.WilsonLoop.Core.TorusNewTerms

@[expose] public section

/-!
# The Common Objects of the Steps from the Constants

`RegionFacts`: what the numbers of a region use of a system with a small coupling; `exists_stepWorld_of_facts`: for constants of the kind of `StepWorldStages` and a system for which the facts hold, every step has the common
objects `StepWorld` for its reference sequence, with the numbers of its regions.
-/

open Set Filter MeasureTheory

open scoped Classical Matrix Matrix.Norms.L2Operator Topology ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks
open DensityTerm.ComponentForm HistoryTests CoreTerm
open WalkFamilies.ActStep GridMaps

variable {N : ℕ} [NeZero N]

namespace ThresholdStage

/-- The depth of the collection does not depend on the torus. -/
theorem _root_.CoreLean.WilsonLoop.CollectionRadii.depth_onTorus (R : CollectionRadii) (C : CubeSystem) (m : ℕ) (h : C.mT ≤ m) : R.depth (C.onTorus m h) = R.depth C :=
  funext fun _ => Nat.find_congr' fun {_} => and_congr_right fun _ => ⟨fun k => ⟨k.1, k.2, k.3, k.4⟩, fun k => ⟨k.1, k.2, k.3, k.4⟩⟩

section Consts

variable {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ} {κ : ℝ} {e : ℕ} {S : ActionStage G L κ e} {D : ThresholdData} {κ₀ b : ℝ} (T : ThresholdStage S D κ₀ b) (C : CubeSystem) (s : StepNumbers)

/-- The radii of the collection. -/
abbrev collection (hα : ∀ i ≤ C.k, 0 < s.α₀ i ∧ 0 < s.α₁ i) : CollectionRadii where
  ρ₀ i := s.α₀ (min i C.k) / T.f
  ρ₁ i := s.α₁ (min i C.k) / T.f
  ρ₂ i := T.cρ * (s.α₀ (min i C.k) / T.f)
  θ := 1 / 2
  ρbar₀ := T.r₀
  ρbar₁ := T.r₁
  ρbar₂ := T.cD * T.r₀
  ρ₀_pos i := div_pos (hα _ (min_le_right _ _)).1 T.f_pos
  ρ₁_pos i := div_pos (hα _ (min_le_right _ _)).2 T.f_pos
  ρ₂_pos i := mul_pos T.cρ_pos (div_pos (hα _ (min_le_right _ _)).1 T.f_pos)
  θ_mem := ⟨le_rfl, by norm_num⟩
  ρbar₀_pos := T.r₀_pos
  ρbar₁_pos := T.r₁_pos
  ρbar₂_pos := mul_pos T.cD_pos T.r₀_pos

/-- The number `StepFrame.oldWeight` of the frame, for the depth `d` of the collection. -/
def frameWeight (d : ℕ → ℕ) (n : ℕ) : ℝ :=
  if h : ((Finset.range (n + 1)).filter fun j => 1 ≤ j ∧ n < j + d j).Nonempty then
    ((Finset.range (n + 1)).filter fun j => 1 ≤ j ∧ n < j + d j).sup' h fun j => 2 ^ 31 * Real.sqrt N * (L : ℝ) ^ 3 * T.CJ / (T.cρ * min (s.α₀ (min j C.k) / T.f) (s.α₀ (min (j + 1) C.k) / T.f))
  else 1

/-- **The constants of the steps**, for the depth `d` of the collection. The torus occurs in them only through this depth, on which it has no influence either (`CollectionRadii.depth_onTorus`). -/
def stepConsts (d : ℕ → ℕ) (Br : ℝ) : StepConsts G where
  hG := S.hG
  R₀ := S.R₀
  P₀ := S.P₀
  ν := S.ν
  κ := κ
  ᾱ₀ := S.ᾱ₀
  ᾱ₁ := S.ᾱ₁
  a₀v := S.K.a₀v
  a₁v := S.K.a₁v
  B₃ := S.K.B₃
  εBF := S.εBF
  cloc := S.cloc
  k := C.k
  eM := e
  𝔫 := S.𝔫
  εmax := S.εmax
  E₁ := 2 * S.E₀
  ref := S.ref
  pots := S.pots C.k
  s := s
  Br := Br
  fR := T.fR
  α₀ := s.α₀
  α₁ := s.α₁
  depth := d
  F := S.F
  Bv := S.Bv
  κp := S.κp
  c₁₂ := S.c₁₂
  C₁₉ := S.C₁₉
  a₃ := S.a₃
  a₅ := S.a₅
  C₁₇ := S.C₁₇
  mv n := createdMoves L ((L : ℝ) ^ e) Br (T.fR / 2 * s.α₀ (n + 1)) (T.fR / 2 * s.α₁ (n + 1)) (T.created.c * (s.α₀ n / T.created.f)) (T.frameWeight C s d n)
  ϱ j := s.ĝ (min j C.k) ^ κ₀

end Consts

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {κ : ℝ} {S : ActionStage G C.L κ C.eM} {D : ThresholdData} {κ₀ b : ℝ} (T : ThresholdStage S D κ₀ b)
  {op : ℕ → ROperationParams} {s₀ : ℝ}

/-- **What the numbers of a region use of a system with a small coupling.** -/
structure RegionFacts [ConnectedSpace G.carrier] {Z : RegionAction S} (Y : RegionStage T Z) (s : StepNumbers) (hα : ∀ i ≤ C.k, 0 < s.α₀ i ∧ 0 < s.α₁ i) (γ : ℝ) (hγ : 0 < γ) : Prop where
  parts : ∀ n < C.k, PartsNums S.𝔫 N (Module.finrank ℝ (HS S.hG)) C.L C.eM Y.cA Y.CA Y.Cr κ (2 * S.E₀) T.K₁ T.K₂ Y.cR Y.Crr jacConst.{0, 0} Y.Kj
    ((2 * S.𝔫.F.RW + 20) * C.L * (C.L : ℝ) ^ S.𝔫.mw + 2 * (C.L : ℝ) ^ admExp S.hG S.R₀ ((by norm_num : 28 ≤ 49).trans S.L49)) (admRad S.hG S.R₀ ((by norm_num : 28 ≤ 49).trans S.L49))
    (admDer S.hG S.R₀ ((by norm_num : 28 ≤ 49).trans S.L49)) Y.c₂ Y.β Y.τ Y.η Y.ε' (s.g n) (s.ϑ n) (s.ϑ n / s.g n) (Y.k₁ * (s.α₀ (n + 1) + s.α₁ (n + 1)))
    (2 * (s.α₀ (n + 1) + s.α₁ (n + 1)) + (s.α₀ (n + 1) + s.α₁ (n + 1))) (Y.k₃ * (s.α₀ (n + 1) + s.α₁ (n + 1)) + (s.α₀ (n + 1) + s.α₁ (n + 1))) (s.turnRadius C.k (2 * T.cθ) (n + 1))
    (2 * s.bdFieldRadius C.k T.ch (n + 1)) ((1 + s.turnRadius C.k (2 * T.cθ) (n + 1)) * (T.K₂ * (s.ϑ n / s.g n) + 5 * ((s.g n)⁻¹ * (2 * s.bdFieldRadius C.k T.ch (n + 1)))))
    ((8 / 3 + 2 * T.K₂) * s.ϑ n) ((s.ϑ n / s.g n) ^ 2 + Y.CA * ((C.L : ℝ) ^ C.eM) ^ (4 : ℕ)) (C.R (n + 1))
  stepParts : StepPartsHold G S.R₀ S.𝔫.rM Z.mP D S.F C.eM S.𝔫.mw S.𝔫.γ S.κp S.c₁₂ S.C₁₉ T.K₂ κ₀ T.KD T.f T.cρ b T.B₀ Y.ct Y.τ stepZeta_bounds.choose Y.c₂ γ hγ
  uncut : ∃ Cu cu : ℝ, UncutTermsHold.{0, 0} S.hG S.K S.eMc Cu cu D S.𝔫.F C.eM S.𝔫.mw S.𝔫.γ S.𝔫.CD κ T.K₂ Y.Crr Y.cR Y.β T.ch Y.c₂ γ hγ
  radii : ∀ n < C.k, ∀ {A : ℝ}, A = s.α₀ (n + 1) + s.α₁ (n + 1) → (0 < Y.k₁ * A ∧ 0 < A ∧ Y.k₁ * A ≤ Y.k₃ * A) ∧
    (0 ≤ 5 / 4 * s.turnRadius C.k T.cθ (n + 1) ∧ 5 / 4 * s.turnRadius C.k T.cθ (n + 1) < s.turnRadius C.k (2 * T.cθ) (n + 1) ∧ ∀ m, 1 ≤ m → m ≤ n + 1 → s.turnRadius C.k T.cθ m ≤ 5 / 4 * s.turnRadius C.k T.cθ (n + 1)) ∧
    (∀ l ≤ n + 1, T.Kτ * T.Kα * s.ε l ≤ Y.k₁ * A ∧ s.α₁ l / T.f ≤ A ∧ s.α₀ l / T.f / T.CJ ≤ Y.k₃ * A) ∧ Y.k₁ * A + (2 * A + A) + (Y.k₃ * A + A) ≤ Y.a
  move : ∀ (op : ℕ → ROperationParams) (s₀ : ℝ), ∀ n < C.k, ∀ S' : SeqDom, S'.L = C.L →
    StepMoveNums (T.consts s hα op s₀) n Z.c₀ Z.C₀ (2 * Y.ct * s.α₀ n) (nearFactor S' n S.F
        (4 * Label.reach C n)) fun m => T.cmv * s.α₀ (min m C.k)
  thr_field : ∀ n < C.k, (8 / 3 + 2 * T.K₂) * s.ϑ n ≤ Z.thr
  old : ∀ n < C.k, ∀ S' : SeqDom, S'.L = C.L → S'.mM = C.eM → 27 ≤ S'.R → ∀ (hmw : S.𝔫.mw ≤ (oldSeq S' n).mM) (hC : RetainedBaseCells (oldSeq S' n) S.𝔫.mw),
    2 * (C.L : ℝ) ^ 3 * FieldNums.η₀ hmw hC S.F S.κp S.C₁₉ (Z.Cb * ((8 / 3 + 2 * T.K₂) * s.ϑ n)) ≤ Y.ct * s.α₀ n / 2 ∧
      (2 + stepZeta_bounds.choose) * (1 / 5 * (C.L : ℝ) ^ 2 * FieldNums.η₀ hmw hC S.F S.κp S.C₁₉ (Z.Cb * ((8 / 3 + 2 * T.K₂) * s.ϑ n))) ≤ 1 / 512
  near : ∀ j, j + 2 ≤ C.k → C.eR j ≤ C.eR (j + 2) + 1
  zero : 0 < C.k → S.K.B₃ * (2 * (C.L : ℝ) ^ 2 * (1 + s.κs) * s.ε 0) ≤ Y.k₁ * (s.α₀ 1 + s.α₁ 1)

/-- **The objects common to the steps with the numbers of the regions**, from the constants and the facts for a small coupling. -/
theorem exists_stepWorld_of_facts [ConnectedSpace G.carrier] {Z : RegionAction S}
    (Y : RegionStage T Z) (s : StepNumbers) (hα : ∀ i ≤ C.k,
    0 < s.α₀ i ∧ 0 < s.α₁ i) (𝓕 : RelicClasses N C)
    (op : ℕ → ROperationParams) (s₀ : ℝ) (nb : BaseNumbers) {ℓr : ℝ} (hℓ : (C.M : ℝ) ≤ ℓr ∧ ℓr ≤ ellT C.L C.mT) {γ : ℝ}
        {hγ : 0 < γ} (hs : s.IsAdmissible { D with γ := γ, γ_pos := hγ } C) (hF : T.Facts s)
        (hY : T.RegionFacts Y s hα γ hγ) (hκs : s.κs ≤ 1 / 4) (hM₂ : S.eMc ≤ C.eM₂) (hMM :
        (C.L + 9) * C.M₂ ≤ C.M) (hsize : 20 * C.M * C.L ^ C.k < C.size) (_hsizeR : ∀ i ≤ C.k,
        516 * C.M * C.R i * C.L ^ i ≤ C.size) :
    ∀ n (hk : n < C.k), (T.frame s hα 𝓕 ℓr op s₀ nb).SeqAgree
        (.torus C.toScales C.eM C.eM_le_mT 27 (n + 1) hk) ∧
      ∃ 𝒲 : StepWorld ((T.frame s hα 𝓕 ℓr op s₀ nb).withSeq (.torus C.toScales C.eM C.eM_le_mT 27
          (n + 1) hk)), 𝒲.consts = T.stepConsts C s ((T.collection C s hα).depth C) S.A.Br ∧
          StepRegionNums 𝒲 hk b := by
  have hwide : 10 * C.L ^ C.eM < C.L ^ C.mT := by
    have h2 : 0 < C.L ^ C.k := pow_pos C.L_pos _
    have h3 : 2 * (10 * C.L ^ C.eM) * C.L ^ C.k < 2 * C.L ^ C.mT * C.L ^ C.k := by
      calc 2 * (10 * C.L ^ C.eM) * C.L ^ C.k = 20 * C.M * C.L ^ C.k := by rw [CubeSystem.M]; ring
        _ < C.size := hsize
        _ = 2 * C.L ^ C.mT * C.L ^ C.k := by rw [Scales.size, pow_add, mul_assoc]
    have h4 := Nat.lt_of_mul_lt_mul_right h3
    omega
  have hκ0 := hs.κs_pos
  have hL1 : (1 : ℝ) ≤ (C.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast C.L_pos)
  have hL2 : (0 : ℝ) < (C.L : ℝ) ^ 2 := zero_lt_one.trans_le hL1
  have hA₀ := D.A₀_pos
  have hA₁ := D.A₁_pos
  have hB₃ := S.B₃_eq
  have hC₁₂ := S.C₁₂_pos
  have hK₂0 : 0 ≤ Real.pi / 2 * S.O.C₁₂ * (D.A₀ / D.A₁) := mul_nonneg (mul_nonneg (div_nonneg Real.pi_pos.le zero_le_two) hC₁₂.le) (div_pos hA₀ hA₁).le
  have hK₂ : 1 ≤ T.K₂ := (le_add_of_nonneg_right hK₂0).trans T.K₂_ge
  have hK₂p : 0 < 8 / 3 + 2 * T.K₂ := by linarith only [hK₂]
  have eε : ∀ j ≤ C.k, (ENNReal.ofReal (s.ε j)).toReal = s.ε j := fun j hj => ENNReal.toReal_ofReal (hF.pos j hj).2.2.1.le
  have eϑ : ∀ j ≤ C.k, (ENNReal.ofReal (s.ϑ j)).toReal = s.ϑ j := fun j hj => ENNReal.toReal_ofReal (hF.pos j hj).2.2.2.1.le
  have hϑε : ∀ j ≤ C.k, s.ϑ j = D.A₁ / D.A₀ * s.ε j := hs.ϑ_eq
  obtain ⟨⟨⟨d₁, d₂⟩, d₃, d₄⟩, d₅⟩ := (le_min_iff.1 T.τ_data).imp_left (fun h => (le_min_iff.1 h).imp le_min_iff.1 le_min_iff.1)
  obtain ⟨v₁, v₂, v₃⟩ := (le_min_iff.1 T.τ_dev).imp_right le_min_iff.1
  -- the bound of the data
  have hdata : ∀ j ≤ C.k, 2 * (C.L : ℝ) ^ 2 * (1 + s.κs) * s.ε j ≤ 5 / 2 * (C.L : ℝ) ^ 2 * T.τ := fun j hj => by
    have h1 := (hF.le j hj).2.1
    have h2 := (hF.pos j hj).2.2.1
    calc 2 * (C.L : ℝ) ^ 2 * (1 + s.κs) * s.ε j ≤ 2 * (C.L : ℝ) ^ 2 * (1 + 1 / 4) * T.τ := by gcongr
      _ = 5 / 2 * (C.L : ℝ) ^ 2 * T.τ := by ring
  have hu : 0 < unitConst S.r C.L := unitConst_pos S.hr.1 C.L_pos
  intro n hk
  refine ⟨T.seqAgree s hα 𝓕 ℓr _, ?_⟩
  let 𝒲 : StepWorld ((T.frame s hα 𝓕 ℓr op s₀ nb).withSeq
      (.torus C.toScales C.eM C.eM_le_mT 27 (n + 1) hk)) :=
    { R₀ := S.R₀, L_eq := S.L_eq, L49 := S.L49, P₀ := S.P₀, good := S.good, ν := S.ν
      numbers := ⟨(pd_spec S).1, (pd_spec S).2.1.trans S.A_eq.1, (pd_spec S).2.2.1.trans S.A_eq.2.1, (pd_spec S).2.2.2.1.trans S.A_eq.2.2.1, (pd_spec S).2.2.2.2.1.trans S.A_eq.2.2.2.1,
        (pd_spec S).2.2.2.2.2.1.trans S.A_eq.2.2.2.2⟩, ϱ_le := S.ϱ_eq.ge, connected := S.conn, block_le := S.block_le, βd_le := S.βd_le
      B₃ := S.K.B₃, εBF := S.εBF, cloc := S.cloc, 𝔫 := S.𝔫, εmax := S.εmax, E₁ := 2 * S.E₀, two_mul_le := le_rfl, pots := S.pots C.k
      thr_pos := fun n hn => mul_pos (by norm_num) (hF.pos n hn.le).2.2.2.1, thr_le := fun n hn => (mul_le_mul (by linarith only [hK₂]) (hF.le n hn.le).2.2.1 (hF.pos n hn.le).2.2.2.1.le (by linarith only [hK₂])).trans T.τ_εmax, g_pos := fun n hn => (hF.pos n hn).2.1
      rM_eq := S.rM_eq, F := S.F, Br_eq := (pd S).setting.pair.one_le_Br, O := S.O, B := S.B, isBoundaryChange := S.isBoundaryChange, cb := S.cb, Cb := S.Cb, δb := S.δb, isBoundaryField := S.isBoundaryField
      oldTests₀ := fun h0 => T.oldTestsNumbers hF hs hα hκs hM₂ h0, ε₀_le := by
        show 2 * (ENNReal.ofReal (s.ε 0)).toReal ≤ S.cb
        rw [eε 0 (Nat.zero_le _)]
        have h1 := (hF.le 0 (Nat.zero_le _)).2.1
        have h2 := mul_le_mul_of_nonneg_right hL1 T.τ_pos.le
        linarith only [h1, h2, d₂, T.τ_pos]
      R50 := fun i _ hi => T.Rm_ge.trans (hF.R_ge i hi)
      field_lt := fun i h1 hi => lt_of_le_of_lt (le_of_eq (by ring)) (hF.field i h1 hi)
      spaces := fun j Ω Ω' h h1 Y a₀ a₁ => layerPairSpace_subset_of_eq (pd S) h h1 Y a₀ a₁
      R24 := fun i hi => (by norm_num : 24 ≤ 50).trans (T.Rm_ge.trans (hF.R_ge i hi))
      classes := T.hasClass hF hα 𝓕 ℓr _ hsize
      mB := S.mB, RB := 21 * S.R₀.L, r₀R := S.r₀R, γR := S.γR, c₅ := S.c₅, cdl := S.cdl, Crm := S.Crm, newR := S.newR, γR_le := S.γR_le, αR := fun l => T.Kτ * (T.Kα * s.ε (min l C.k))
      regularRoots := (T.roots_spec hF hα 𝓕 ℓr _).1, pairs_of := fun j hj _ X q hq => by
        have h1 := (hF.le j hj).2.2.2.1
        have h2 := (hF.le j hj).2.2.2.2
        have p1 := (hF.pos j hj).2.2.2.2.1
        have p2 := (hF.pos j hj).2.2.2.2.2
        obtain ⟨g1, g2⟩ := le_min_iff.1 T.fR_small
        have a1 : T.fR * s.α₀ j ≤ S.ᾱ₀ := (mul_le_mul_of_nonneg_left h1 T.fR_pos.le).trans g1
        have a2 : T.fR * s.α₁ j ≤ S.ᾱ₁ := (mul_le_mul_of_nonneg_left h2 T.fR_pos.le).trans g2
        refine (exists_mem_pairSpace_of_upstream G S.hG G.isClosed_mats S.conn S.R₀ S.P₀ S.good S.L_half S.one_le_hL S.pairGrid).choose_spec.2 (pd S) (.torus C.toScales C.eM C.eM_le_mT 27 (n + 1) hk) S.L_eq
          (pd_spec S).1 (by have h := S.block_le; rwa [← S.A_eq.2.2.2.1, ← (pd_spec S).2.2.2.2.1] at h) (mul_pos T.fR_pos p1).le (mul_pos T.fR_pos p2)
          (((mul_le_mul_of_nonneg_left a1 hL2.le).trans S.pair_le₀).trans (min_le_right _ _)) (((mul_le_mul_of_nonneg_left a2 (Nat.cast_nonneg _)).trans S.pair_le₁).trans (min_le_right _ _)) S.hr ?_ q hq
        have h := S.pair_exp
        rw [← (pd_spec S).2.2.2.2.2.2.1] at h
        refine le_trans (sub_le_sub_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left a1 ?_)) 1) h
        exact mul_nonneg (by positivity) (zero_le_one.trans (pd S).setting.pair.one_le_Br)
      κ_ge := S.κ_ge, κ_nonneg := (by norm_num : (0 : ℝ) ≤ 40).trans S.κ_40, E₀_pos := zero_lt_one.trans_le S.one_le_E₀, Ec_nonneg := fun j hj => (mul_pos T.E₀c_pos (Real.rpow_pos_of_pos (hF.pos j hj).1 _)).le
      layNew_le := fun _ _ _ _ => le_rfl, cp := S.cp, Cp := S.Cp, isLayerPlaq := S.isLayerPlaq, cb_le := S.cb_le
      data_le := fun j hj => ⟨((hdata j hj).trans d₂).trans S.cb_le, (hdata j hj).trans d₁⟩, data_new := fun n hn => by
        show 2 * ((1 + s.κs) * (ENNReal.ofReal (s.ε (n + 1))).toReal) ≤ 2 * (C.L : ℝ) ^ 2 * (1 + s.κs) * s.ε (n + 1)
        rw [eε _ hn]
        have h1 : 0 ≤ (1 + s.κs) * s.ε (n + 1) := mul_nonneg (by linarith only [hκ0]) (hF.pos _ hn).2.2.1.le
        have h2 := mul_le_mul_of_nonneg_right hL1 h1
        linarith only [h2], dev_le := fun n hn => by
        show S.O.C₁₂ * (ENNReal.ofReal (s.ε n)).toReal ≤ S.cp
        rw [eε _ hn.le]
        exact ((mul_le_mul_of_nonneg_left (hF.le n hn.le).2.1 hC₁₂.le).trans v₁).trans S.cb_le, lay_step := fun n hn _ l hl => by
        refine le_of_eq ?_
        show layerBound (S := S) s C.k n l + S.Cp * ((((C.L : ℝ) ^ 16) ^ (n - l - 1))⁻¹ * (S.O.C₁₂ * (ENNReal.ofReal (s.ε n)).toReal)) = layerBound (S := S) s C.k (n + 1) l
        rw [layerBound, layerBound, Finset.sum_Ico_succ_top hl, eε n hn.le, min_eq_left hn.le]; ring, lay_zero := fun h0 => by
        show S.K.B₃ * (2 * (C.L : ℝ) ^ 2 * (1 + s.κs) * s.ε 0) ≤ layerBound (S := S) s C.k 1 0
        have h1 : 0 ≤ S.K.B₃ * (C.L : ℝ) ^ 2 * s.ε 0 := mul_nonneg (mul_nonneg (zero_le_one.trans hB₃) hL2.le) (hF.pos 0 (Nat.zero_le _)).2.2.1.le
        have h2 : 0 ≤ S.Cp * ∑ i ∈ Finset.Ico 0 1, (((C.L : ℝ) ^ 16) ^ (i - 0 - 1))⁻¹ * (S.O.C₁₂ * s.ε (min i C.k)) :=
          mul_nonneg S.isLayerPlaq.2.1.le (Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (mul_nonneg hC₁₂.le (hF.pos _ (min_le_right _ _)).2.2.1.le))
        rw [layerBound, Nat.zero_min]
        have h3 := mul_le_mul_of_nonneg_right hκs h1
        linarith only [h1, h2, h3], lay_top := fun n hn => by
        show 2 * S.K.B₃ * (ENNReal.ofReal (s.ε (n + 1))).toReal ≤ layerBound (S := S) s C.k (n + 1) (n + 1)
        rw [layerBound, Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero, eε _ hn, min_eq_left hn]
        have h1 : 0 ≤ S.K.B₃ * s.ε (n + 1) := mul_nonneg (zero_le_one.trans hB₃) (hF.pos _ hn).2.2.1.le
        have h2 := mul_le_mul_of_nonneg_right hL1 h1
        linarith only [h1, h2], lay_root := fun m hm l i hli him => T.layerBound_le hF hm hli him, αr_pos := fun l hl => mul_pos T.Kα_pos (hF.pos _ (min_le_right _ _)).2.2.1
      simple := S.simple, Ct_nonneg := S.Ct_pos.le, Cs_nonneg := zero_le_one.trans S.Cs_ge, ℓr_le := hℓ.2, ᾱ₀_pos := S.ᾱ₀_pos, ᾱ₁_pos := S.ᾱ₁_pos, ᾱ_le_beta := S.ᾱ_le_beta
      hL := S.hL, L_half := S.L_half, one_le_hL := S.one_le_hL, pairGrid := S.pairGrid, pair_le₀ := S.pair_le₀, pair_le₁ := S.pair_le₁
      pair_exp := by have h := S.pair_exp; rwa [← (pd_spec S).2.2.2.2.2.2.1] at h,
                       regularPairs_eq := fun _ _ _ _ => rfl, Ec_pos := fun j hj _ =>
                       mul_pos T.E₀c_pos (Real.rpow_pos_of_pos (hF.pos j hj).1 _), θr₀_pos :=
                       mul_pos one_half_pos T.r₀_pos, setting :=
                       (T.consts s hα op s₀).minimiserSetting S.hK hM₂
      isOldTests := S.isOldTests, mean := rfl, cr := S.cr, isReference := S.isReference, cd := S.cd, isBoundaryDefined := S.isBoundaryDefined, cs := S.cs, cs_a₁v := S.cs_a₁v, cs_avg := S.cs_avg, cs_εBF := S.cs_εBF, cs_cloc := S.cs_cloc
      split := fun n hn => T.splitNums hF hs hα 𝓕 ℓr hκs hM₂ hMM _ hn, thrO_pos := fun n hn => mul_pos hK₂p (hF.pos n hn.le).2.2.2.1, thrO_le := fun n hn => (mul_le_mul_of_nonneg_left (hF.le n hn.le).2.2.1 hK₂p.le).trans T.τ_εmax, thr_small := fun n hn => by
        show 0 < (ENNReal.ofReal (s.ϑ n)).toReal ∧ (ENNReal.ofReal (s.ϑ n)).toReal ≤ 1 / 64
        rw [eϑ _ hn.le]
        exact ⟨(hF.pos n hn.le).2.2.2.1, (hF.le n hn.le).2.2.1.trans T.τ_small⟩
      fieldClose := S.fieldClose _ _ rfl (by exact (T.consts s hα op s₀).heMc) rfl, c_bc_le :=
          S.c_bc_le, one_le_hS := S.one_le_hS, gridGood := S.gridGood, cGam_le :=
          S.cGam_le, γ_le := S.γ_le
      wide := hwide, R27 := le_rfl, minB₃ := le_rfl, εBF_nonneg := S.εBF_pos.le, cloc_pos := S.cloc_pos, stepData := S.stepData, reference := S.reference, inv_M_le := S.inv_M_le, E' := S.E', steps := fun n => (pd_spec S).2.2.2.2.2.2.1 ▸ S.steps C.k n, E'_le := S.E'_le
      thr_c11 := fun n hn => (hF.thr n hn).1, thr_exp := fun n hn => (hF.thr n hn).2, thr_sharp := hF.thr_sharp, M_le_ℓr := hℓ.1
      ᾱ_le_collected := S.ᾱ_le_collected
      pn := T.pairNums hF hα 𝓕 ℓr _ (Nat.succ_le_of_lt (Nat.zero_lt_of_lt hk)), rn := T.newRNums hF hα 𝓕 ℓr _ hs, gain_le := fun n hn => by
        have hE0 : 0 < S.E₀ := zero_lt_one.trans_le S.one_le_E₀
        have hE := T.E₀c_pos
        have hEn := hF.Ec_le (n + 1) hn
        have h0 : ∀ j ≤ C.k, 0 < T.E₀c * s.ĝ j ^ (κ₀ - 4) := fun j hj => mul_pos hE (Real.rpow_pos_of_pos (hF.pos j hj).1 _)
        refine ⟨T.E₀c * s.ĝ (n + 1) ^ (κ₀ - 4) / S.E₀, div_pos (h0 _ hn) hE0, (div_le_one hE0).2 (hEn.trans S.one_le_E₀), fun j _ hj => ?_, ?_⟩
        · show T.E₀c * s.ĝ j ^ (κ₀ - 4) ≤ T.E₀c * s.ĝ (n + 1) ^ (κ₀ - 4) / S.E₀ * S.E₀
          rw [div_mul_cancel₀ _ hE0.ne']
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hF.pos j (hj.trans hn.le)).1.le (hF.Ec_mono j (n + 1) (hj.trans (Nat.le_succ n)) hn) (by have := T.κ₀_gt; linarith only [this])) hE.le
        · have h2 : Real.exp (-3 * κ) ≤ 1 / 2 := by
            have h3 := Real.add_one_le_exp (3 * κ)
            have h4 : (2 : ℝ) ≤ Real.exp (3 * κ) := by linarith only [h3, S.κ_40]
            rw [show -3 * κ = -(3 * κ) by ring, Real.exp_neg, one_div]
            exact inv_anti₀ two_pos h4
          refine (mul_le_mul (div_le_self (h0 _ hn).le S.one_le_E₀) h2 (Real.exp_pos _).le (h0 _ hn).le).trans (le_of_eq ?_)
          exact (div_eq_mul_one_div _ _).symm }
  refine ⟨𝒲, (rfl : 𝒲.consts = T.stepConsts C s ((T.collection C s hα).depth C) (pd S).setting.pair.Br).trans (congrArg (T.stepConsts C s ((T.collection C s hα).depth C)) (pd_spec S).2.2.2.2.2.2.1), ⟨?_, ?_, ?_, ?_⟩⟩
  · have hm : fieldMove ((T.frame s hα 𝓕 ℓr op s₀ nb).withSeq (.torus C.toScales C.eM C.eM_le_mT 27
      (n + 1) hk)) n ≤ T.mv := by
      refine le_trans ?_ T.mv_ge
      show 7 / 6 * (1 + 2 * (C.L : ℝ) ^ 3 * unitConst S.r C.L) * ((8 / 3 + 2 * T.K₂) * s.ϑ n) ≤ _
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hF.le n hk.le).2.2.1 hK₂p.le) (mul_nonneg (by norm_num) (add_nonneg zero_le_one (mul_nonneg (by positivity) hu.le)))
    obtain ⟨⟨m₁, m₂⟩, m₃, m₄, m₅⟩ := (le_min_iff.1 T.mv_min).imp le_min_iff.1 fun h => (le_min_iff.1 h).imp_right le_min_iff.1
    have hmm := mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 4)) (2 * ((C.L : ℝ) ^ 2 * (S.K.B₃ * S.cs)))) T.mv_const
    have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    exact { coord := le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hF.le n hk.le).2.2.1 hK₂p.le) (add_nonneg zero_le_two (mul_nonneg (by positivity) hu.le))) T.coord
            move_le := hm.trans T.mv_le, move_lt := hm.trans_lt T.mv_lt
            data_le := (add_le_add_right (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 4)) _).trans T.mv_data
            le_a₁v := hmm.trans m₁, le_curr := (le_div_iff₀' (Real.sqrt_pos.2 hN)).1 (hmm.trans m₂), le_a₀v := (le_div_iff₀' (by positivity)).1 (hmm.trans m₃), le_cb := hmm.trans m₄, le_cd := hmm.trans m₅
            mean := le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 8)) _) (by positivity)) (Real.sqrt_nonneg _)) T.mv_mean
            weight_le := (hF.weight n hk).trans (eϑ n hk.le).ge }
  · exact { agree := fun D' j hj => S.agree ((T.frame s hα 𝓕 ℓr op s₀ nb).withSeq
              (.torus C.toScales C.eM C.eM_le_mT 27 (n + 1) hk)).D₀.toSeqDom
              ((T.frame s hα 𝓕 ℓr op s₀ nb).withSeq (.torus C.toScales C.eM C.eM_le_mT 27
              (n + 1) hk)).Q₀ S.L_eq rfl (pd_spec S).1 (pd S).setting.layer_ϱb.ge
              ((pd_spec S).2.2.2.2.1.trans S.A_eq.2.2.2.1) _ _ _ _ _ _ _ _ hj, block := S.mw_block,
              second := S.second }
  · exact ⟨fun S' n h => S.ops.bg S' n (h.trans S.L_eq)⟩
  · have hL49 : 49 ≤ C.L := by rw [S.L_eq]; exact S.L49
    have hLR : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
    obtain ⟨A, hA⟩ : ∃ A, A = s.α₀ (n + 1) + s.α₁ (n + 1) := ⟨_, rfl⟩
    obtain ⟨⟨r1, r2, r3⟩, ⟨r4, r5, r6⟩, r7, r8⟩ := hY.radii n hk hA
    have hAa : A ≤ Y.a := by linarith only [r1, r2, r3, r8]
    have hta : Y.k₁ * A ≤ Y.a := by linarith only [r1, r2, r3, r8]
    have h2A : 2 * A < Y.a := by linarith only [r1, r2, r3, r8]
    have ha0 : 0 < Y.a := r2.trans_le hAa
    have hL2a : 1 * Y.a ≤ (C.L : ℝ) ^ 2 * Y.a := mul_le_mul_of_nonneg_right hL1 ha0.le
    have hα0 := (hF.pos n hk.le).2.2.2.2.1
    have hcα : 0 < Y.ct * s.α₀ n := mul_pos Y.ct_pos hα0
    have hmove := hY.move op s₀ n hk (.torus C.toScales C.eM C.eM_le_mT 27 C.k le_rfl : DomainSeq
        C.toScales C.eM C.eM_le_mT 27).toSeqDom rfl
    obtain ⟨Cu, cu, huncut⟩ := hY.uncut
    obtain ⟨Dd, tt, m, q, rr, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩ := exists_regionLengths hL49 Z.block_act (T.Rm_ge.trans (hF.R_ge (n + 1) hk)) S.𝔫.F.δI_pos Y.cR_le Y.Crr_ge
    have hrel : ∀ j ≤ C.k, 0 < relicCount C s.ĝ j := fun j hj => by
      have h1 := (hF.pos j hj).1
      have h2 := (hF.le j hj).1.trans T.τ_small
      have h3 : 1 < (s.ĝ j ^ 2)⁻¹ := (one_lt_inv₀ (pow_pos h1 2)).2 (pow_lt_one₀ h1.le (by linarith only [h2]) two_ne_zero)
      have h4 : (0 : ℝ) < C.R j := by exact_mod_cast (Nat.pow_pos C.L_pos : 0 < C.R j)
      exact mul_pos (mul_pos (mul_pos two_pos PolymerGrid.D7_pos) (by positivity)) (pow_pos (Real.log_pos h3) 2)
    have hB0 := T.B₀_pos
    have hMT : C.eM < C.mT := by
      have h : C.L ^ C.eM < C.L ^ C.mT := by omega
      exact (Nat.pow_lt_pow_iff_right (by omega)).1 h
    have heM : 6 ≤ C.eM := by have := S.eMc_le; omega
    have hmwe : S.𝔫.mw < C.eM := by
      have h1 : 1 ≤ C.L ^ S.𝔫.mw := Nat.pow_pos C.L_pos
      have h2 : C.L ^ S.𝔫.mw * 2 ≤ (24 + 2 * S.𝔫.F.RW) * C.L ^ S.𝔫.mw * C.L := by
        calc C.L ^ S.𝔫.mw * 2 ≤ C.L ^ S.𝔫.mw * C.L := Nat.mul_le_mul_left _ (by omega)
          _ ≤ (24 + 2 * S.𝔫.F.RW) * C.L ^ S.𝔫.mw * C.L := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))
      have h3 := h2.trans Z.block_act
      exact (Nat.pow_lt_pow_iff_right (by omega)).1 (by omega : C.L ^ S.𝔫.mw < C.L ^ C.eM)
    have hq0 : (0 : ℝ) ≤ (2 * S.𝔫.F.RW + 20) * C.L * (C.L : ℝ) ^ S.𝔫.mw + 2 * (C.L : ℝ) ^ Z.mW := by positivity
    have hq1 : (C.L : ℝ) ^ 3 * (Y.k₁ * A) ≤ (C.L : ℝ) ^ 3 * Y.a := mul_le_mul_of_nonneg_left hta (by positivity)
    refine ⟨⟨Y.k₁ * A, A, Y.k₃ * A, A, 5 / 4 * s.turnRadius C.k T.cθ (n + 1), s.turnRadius C.k (2 * T.cθ) (n + 1),
        (1 + s.turnRadius C.k (2 * T.cθ) (n + 1)) * (T.K₂ * (s.ϑ n / s.g n) + 5 * ((s.g n)⁻¹ * (2 * s.bdFieldRadius C.k T.ch (n + 1)))), rr, (s.ϑ n / s.g n) ^ 2 + Y.CA * ((C.L : ℝ) ^ C.eM) ^ (4 : ℕ),
        Z.c₀, Z.C₀, Y.ct * s.α₀ n, 2 * Y.ct * s.α₀ n, Y.cA, Y.CA, Y.Cr, Y.cR, Y.Crr, Y.Kj, Y.c₂, Y.β, Y.τ, Y.η, Y.ε', S.Bv, S.κp, S.c₁₂, S.C₁₉, S.a₃, S.a₅, S.cloc, S.C₁₇, 1, 1, stepZeta_bounds.choose, κ₀, T.KD, T.f, T.cρ,
        Y.ct, T.ch, Cu, cu, Y.c₃, fun i => 2 * T.B₀ * relicCount C s.ĝ i, Dd, tt, m, q, Z.mP, 0, 0, 1, { D with γ := γ, γ_pos := hγ }⟩, ?_, ⟨Z.Cb * ((8 / 3 + 2 * T.K₂) * s.ϑ n), 1, Y.ct * s.α₀ n / 2, ?_⟩, ?_⟩
    · exact { admissible := hs, parts := by rw [hA]; exact hY.parts n hk, τ_nonneg := Y.τ_nonneg, y₀_eq := rfl, K₂_pos := zero_lt_one.trans_le hK₂, ϑ_eq := rfl, stepParts := hY.stepParts, uncut := huncut, field_eq := rfl
              act := fun S' h => S.ops.act S' n (h.trans S.L_eq), γr_nonneg := zero_le_one.trans Z.actGood.one_le_γr, cGam'_pos := Z.actGood.cGam'_pos, cGam'_le := Z.actGood.cGam'_le, cGam_le := Z.actGood.cGam_le
              cE_le := Z.actGood.cE_le, ccube_le := Z.actGood.ccube_le.trans (by norm_num), cGam_jac := Z.actGood.cGam_le_bound, γ_pos := S.γF_pos, β_pos := Z.actGood.β_eq ▸ S.A.βd_pos
              β_le := (Z.actGood.β_eq.trans (pd_spec S).2.1.symm).le, βd_lt := (pd_spec S).2.1 ▸ S.A.βd_lt_one, RX_ge := by rw [Z.actGood.RX_eq]; omega, κM := Z.κM, κ_kappaL := S.κ_L
              E₁_ge := by have h := S.one_le_E₀; show 1 ≤ 2 * S.E₀; linarith only [h], C₁₀_pos := S.C₁₀_pos, Kj_ge := Y.Kj_ge
              objs := fun S' h1 h2 hj hw hR hO hmw hC ΩD _ hg Q q1 q2 q3 q4 => S.objs S' n (h1.trans S.L_eq) h2 hj hw hR hO hmw hC ΩD hg Q q1 q2 q3 (q4.trans ((pd_spec S).2.1.trans S.F_β)), sizes := fun S' h1 h2 h3 h4 h5 h6 => S.sizes S' n (h1.trans S.L_eq) h2 h3 h4 h5 h6
              omega_le := fun S' h1 h2 h3 => pow_layerOmega_le S.F 12 h1 h2 h3 S.omega, zeta :=
                  fun S' h1 h2 h3 => stepZeta_bounds.choose_spec.2 S' h3.le
                  (by rw [h1, h2]; exact (by omega : 6 ≤ C.L).trans (Nat.le_self_pow
                        (by have := S.eMc_le; omega) _))
              objs_eq := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, F_β := (S.F_β.symm.trans (pd_spec S).2.1.symm), κp_ge := S.κp_ge, κ_ge := S.κ_created
              M_ge := (by omega : 8 ≤ C.L).trans (Nat.le_self_pow (by have := S.eMc_le; omega) _), M₂_le := hMM, mw_ge := S.mw_ge, mw_lt := hmwe, block_act := Z.block_act
              block_walk := le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by have h := S.RW_le; exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 h) 24))) Z.block_act, exp_adm := Z.exp_adm, exp_parts := Z.exp_parts
              levels := fun S' h1 h2 h3 => eight_le_nn (h1 ▸ hL49) (h3 ▸ hk) S'.one_le_mT, size_ge := fun S' h1 h2 h3 h4 => gridSide_le_ellT (h1 ▸ hL49) (h4 ▸ hk) (by rw [h1, h2, h3]; exact hwide)
              diam_le := l1, tt_ge := l2, tt_le := l3, m_le := l4, Dd_le := l5, Dd_ge := l6, rr_ge := l7, q_le := l8, q_le_m := l9, q_ge := l10
              Crr_ge := le_trans (Real.exp_le_exp.2 (by linarith only [])) Y.Crr_ge
              θ₀_nonneg := r4, θ₀_lt := r5, ε_pos := r2, rotation_le := fun m h1 _ h2 => r6 m h1 h2
              τr_le := fun l hl => by
                show T.Kτ * (T.Kα * s.ε (min l C.k)) ≤ _
                rw [min_eq_left (hl.trans hk), ← mul_assoc]; exact (r7 l hl).1
              ρ₁_le := fun l hl => by
                show s.α₁ (min l C.k) / T.f ≤ _
                rw [min_eq_left (hl.trans hk)]; exact (r7 l hl).2.1
              ρ₀_le := fun l hl => by
                show s.α₀ (min l C.k) / T.f / T.CJ ≤ _
                rw [min_eq_left (hl.trans hk)]; exact (r7 l hl).2.2
              ν₁_lt := hAa.trans_lt Y.a_lt, t₀_le := r3, reads := Y.reads, read_le :=
                  r8.trans Y.a_c₃, move := fun S' h => hY.move op s₀ n hk S' h, moveConst :=
                  Z.moves, c₀_le := Z.c₀_le, c₀_log := Z.c₀_log
              Da_le := by
                have h1 := Y.Da_le
                have h2 : 49 ≤ C.M * C.R (n + 1) * C.L := hL49.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos C.L_pos) (Nat.pow_pos C.L_pos)))
                show (T.Da + 3) * C.L ^ n ≤ 3 * (C.M * C.R (n + 1) * C.L ^ (n + 1))
                calc (T.Da + 3) * C.L ^ n ≤ 3 * (C.M * C.R (n + 1) * C.L) * C.L ^ n := Nat.mul_le_mul_right _ (by omega)
                  _ = 3 * (C.M * C.R (n + 1) * C.L ^ (n + 1)) := by ring, tsm_le := by
                show 2 * Y.ct * s.α₀ n ≤ T.cρ * (s.α₀ (min n C.k) / T.f)
                rw [min_eq_left hk.le]
                calc 2 * Y.ct * s.α₀ n ≤ T.cρ / T.f * s.α₀ n := mul_le_mul_of_nonneg_right Y.ct_le hα0.le
                  _ = T.cρ * (s.α₀ n / T.f) := by ring
              radii_valid := fun i hi l hl => ⟨fun j _ _ => (hF.turn j).1, hl, fun j _ _ => (hF.turn j).2⟩
              t₀_move := (mul_le_mul_of_nonneg_left hta hL2.le).trans Y.a_move, ν₁_move := by have h := Y.a_move; show 2 * A < Z.c₀; linarith only [h, h2A, hL2a]
              ts_nonneg := hcα.le, ts_lt := by show Y.ct * s.α₀ n < 2 * Y.ct * s.α₀ n; linarith only [hcα], ts_ge := le_rfl
              Kb_nonneg := fun m => mul_nonneg (by linarith only [hB0]) (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two PolymerGrid.D7_pos.le) (by positivity)) (sq_nonneg _)), Kb_le := fun i => le_rfl, Kb_gt := fun r hr => by
                have h1 := mul_pos hB0 (hrel r.1 (hr.trans hk.le))
                show T.B₀ * relicCount C s.ĝ r.1 < 2 * T.B₀ * relicCount C s.ĝ r.1
                linarith only [h1]
              ϱ_le := fun i hi => by
                have h1 := Real.rpow_nonneg (hF.pos i (hi.trans hk.le)).1.le κ₀
                show 0 ≤ s.ĝ (min i C.k) ^ κ₀ ∧ s.ĝ (min i C.k) ^ κ₀ ≤ _
                rw [min_eq_left (hi.trans hk.le)]; exact ⟨h1, le_rfl⟩
              depth_le := le_of_eq rfl, coll₀ := fun i hi => congrArg (fun j => s.α₀ j / T.f) (min_eq_left (hi.trans hk.le)), coll₁ := fun i hi => congrArg (fun j => s.α₁ j / T.f) (min_eq_left (hi.trans hk.le))
              coll₂ := fun i _ => rfl, bP_nonneg := Y.bP_nonneg, bP_le := Y.bP_le }
    · exact { walk := fun 𝒢 hj hmw hC O h1 h2 h3 hs => (Z.walk (F := S.F) (C₁₉ := S.C₁₉) S.c₁₂_pos Z.a₃_pos Z.a₅_pos S.γF_pos.le (RegionAction.one_lt_κp S) one_pos).choose_spec.2 _ (hY.thr_field n hk) 𝒢 O hs Z.md_le
                (by rw [h1]; exact Z.Nw_le) (fun hm => by show Z.R₂ ≤ 𝒢.S.R * 𝒢.S.L ^ (𝒢.S.mM - Z.md); rw [h1, h3, 𝒢.mM_eq]; exact Z.R₂_le)
                (by show 𝒢.S.mM + n ≤ 𝒢.S.mT + 𝒢.S.k; rw [𝒢.mM_eq, h2, 𝒢.k_eq]; exact Nat.add_le_add hMT.le hk.le) (level_size_all 𝒢.S (by rw [h2]; omega)) (s.g n) (hF.pos n hk.le).2.1, η_pos := half_pos hcα, η_le := le_of_eq (by show 2 * (Y.ct * s.α₀ n / 2) = Y.ct * s.α₀ n; ring), η₀_le := hY.old n hk
              ts_le := (mul_le_mul_of_nonneg_left (hF.le n hk.le).2.2.2.1 Y.ct_pos.le).trans Y.ct_half, η_move := by have h := hmove.ts_le; show Y.ct * s.α₀ n / 2 ≤ Z.c₀; linarith only [h, hcα]
              cloc_move := Z.cloc_move, cloc_nonneg := S.cloc_pos.le, cloc_le := Z.cloc_le, C₁₉_nonneg := S.C₁₉_pos.le, cζ_nonneg := stepZeta_bounds.choose_spec.1.le
              a₀v_nonneg := S.K.a₀v_pos.le, a₀v_le := S.K.a₀v_le_regAvgSmallConst, cs_cd := S.cs_cd, L_le := by
                have h1 : 0 < S.eMc := Nat.pos_of_ne_zero fun h0 => by
                  have h2 := S.L_mul_le
                  rw [h0, pow_zero] at h2
                  have h3 : C.L ≤ C.L * (S.K.R₂ + 1) * S.K.M₁ := by
                    rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos
                        (Nat.succ_pos _) S.K.M₁_pos)
                  omega
                show 2 * C.L ≤ 27 * C.L ^ S.eMc
                exact Nat.mul_le_mul (by norm_num) (Nat.le_self_pow h1.ne' _), eR_le := fun m hm => hY.near m (hm.trans hk.le), B₀_nonneg := hB0.le }
    · exact { zero_le := fun h0 => by subst h0; rw [hA]; exact hY.zero hk
              hold := ⟨Z.c5', Z.B2', Z.mW, Z.cw, Z.Cw, Z.weight, Z.weight_low, (by have := S.eMc_le; omega : S.eMc + 5 ≤ C.eM), Z.exp_weight, hta.trans Y.a_cw, (mul_le_mul_of_nonneg_left hq1 hq0).trans Y.a_reg, (mul_le_mul_of_nonneg_left hq1 (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hL2.le) Z.B2'_nonneg) hq0)).trans Y.a_der, (mul_le_mul_of_nonneg_left hta (by positivity)).trans Y.a_γ, hta.trans Y.a_N,
                (mul_le_mul_of_nonneg_left hta Z.Cw_pos.le).trans_lt Y.a_curr, le_trans (mul_le_mul_of_nonneg_left (CoreTerm.stayCost_le_of_le Z.Cw_pos.le hta (lt_min (div_pos one_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))))) (lt_min (div_pos Z.actGood.cGam'_pos (by positivity)) (div_pos S.γF_pos (by positivity)))).le) (S.𝔫.F.gapFactor_nonneg N S.R₀ S.𝔫.CD)) Y.a_gap, Z.Cw_pos.le⟩
              cut := le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (hF.R_ge (n + 1) hk)) Y.cR_nonneg))) ((Real.exp_pos _).le.trans Y.Crr_ge)) (Real.exp_pos _).le) (S.𝔫.F.gapFactor_nonneg N S.R₀ S.𝔫.CD)) Y.cut
              gap := by
                obtain ⟨Mc, M₁, a₉, g1, g2, g3, g4⟩ := Z.gap
                exact ⟨Mc, M₁, a₉, g1, g2, g3, g4, S.cloc_pos⟩ }

end ThresholdStage

end CoreLean.WilsonLoop

end
