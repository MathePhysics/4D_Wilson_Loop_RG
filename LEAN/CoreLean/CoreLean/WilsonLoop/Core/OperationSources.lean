module

public import CoreLean.WilsonLoop.Core.OperationSizes
public import CoreLean.WilsonLoop.Core.OuterOperationMargins
public import CoreLean.WilsonLoop.Core.OuterOperationNumbers
public import CoreLean.WilsonLoop.Core.OuterOperationSetup
public import CoreLean.WilsonLoop.Core.SecondLinkSource

/-!
# The sources of the second link of an operation

Core, `prop:chain-excess` (the proof, "The sources of the links") for an operation with small couplings.

* `OperationConstants.sourceFactor`, `OperationConstants.boxFactor`: the numbers of the two parts of the profile.
* `forSmall_secondSource`: the source of the second link along the family and at the real centre.
-/

@[expose] public section

open Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Label Cubes Lattices SeqDom SequenceAverages PairConcrete ParamExp

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The factor of `c_b` in the source of the second link** (Core, the proof of `prop:chain-excess`): it depends on `L`, `C_fl`, and `C_l` only. -/
def OperationConstants.sourceFactor {B : OperationBase G} (K : OperationConstants G B) : ℝ :=
  4 * (B.L : ℝ) ^ 2 * (2070 * (1 + K.ν.nearFactor B.L K.m.Cfl * (1 + K.m.Cl)) + 4 * (B.L : ℝ) ^ 2 * K.m.Cl)

/-- The factor of the part which decays with the distance from the boxes. It depends also on `C₂₈`, `C_ς`, and the block size `M = L^e`. -/
def OperationConstants.boxFactor {B : OperationBase G} (K : OperationConstants G B) : ℝ :=
  4 * (B.L : ℝ) ^ 2 * (2070 * ((K.m.C₂₈ + K.ν.nearFactor B.L K.m.Cfl * Real.exp (B.rate / 4)) * K.Cς) + 8 * (B.L : ℝ) ^ 2 * (K.m.C₂₈ * (B.L : ℝ) ^ K.e * B.L * K.Cς))

theorem OperationConstants.sourceFactor_pos {B : OperationBase G} (K : OperationConstants G B) : 0 < K.sourceFactor := by
  have hL : (0 : ℝ) < B.L := by exact_mod_cast (show 0 < 28 by norm_num).trans_le B.hL
  have h₁ : 0 ≤ K.ν.nearFactor B.L K.m.Cfl := FlowNumbers.nearFactor_nonneg K.hcol.nonneg
  have h₂ : 0 ≤ K.m.Cl := K.hlink.nonneg
  unfold sourceFactor
  positivity

theorem OperationConstants.boxFactor_nonneg {B : OperationBase G} (K : OperationConstants G B) : 0 ≤ K.boxFactor := by
  have h₁ : 0 ≤ K.ν.nearFactor B.L K.m.Cfl := FlowNumbers.nearFactor_nonneg K.hcol.nonneg
  have h₂ : 0 ≤ K.m.C₂₈ := K.hm.2.2
  have h₃ : 0 ≤ K.Cς := K.hCς
  unfold boxFactor
  positivity

/-- The factor of `c_b` does not depend on the constants which are chosen after `c_b`. -/
theorem OperationConstants.isBoundaryFree_sourceFactor {B : OperationBase G} : OperationConstants.IsBoundaryFree (G := G) (B := B) OperationConstants.sourceFactor := fun _ ↦ rfl

variable {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

/-- **The profile of the source of the second link of an operation.** -/
def OperationFamily.secondProfile (S : OperationFamily G K T f c ϖ a C n) (x : Site C.size) : ℝ :=
  S.A.h𝒳.sourceProfile S.A.hL S.Φ.ρ.ρ₀ (B.rate / 8) (K.sourceFactor * K.cb) K.boxFactor x

open OperationFamily

/-- **The kernel moves the profile of the layers of an operation** (Core, `lem:move-sources`(i)). -/
theorem forSmall_layerKernel (B : OperationBase G) : ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦ (∀ i, 0 ≤ S.Φ.ρ.ρ₀ i) ∧ 16 * Real.log C.L ≤ K.ν.rate * (27 * (C.L : ℝ) ^ C.eM) ∧
    ∀ (x y : Site C.size) (d : ℝ), (S.A.h𝒳.chainNewSeq S.A.hL).siteDist x y ≤ d → Real.exp (-(K.ν.rate / 8) * d) * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ y ≤ 4 * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ x := by
  have hker : ForSmallOperations B fun {_ _ f _ _ a C _} S ↦ (∀ i, 0 ≤ S.Φ.ρ.ρ₀ i) ∧ (∀ i ≤ C.k, S.Φ.ρ.ρ₀ i = a.α₀ i / f) ∧ ∀ {e R : ℕ} {he : e ≤ C.mT} [NeZero R]
      (D : DomainSeq C.toScales e he R) {δ : ℝ}, 0 ≤ δ → Real.log 4 ≤ δ * (R * (C.L : ℝ) ^ e) → ∀ {n : ℕ}, n ≤ C.k → ∀ x y, D.toDomSeq.sc x ≤ n → D.toDomSeq.sc y ≤ n → ∀ d, D.siteDist x y ≤ d →
      let i := D.toDomSeq.sc x
      let j := D.toDomSeq.sc y
      Real.exp (-δ * d) * (2⁻¹ ^ (n - j) * (a.α₀ j / f)) ≤ 4 * (2⁻¹ ^ (n - i) * (a.α₀ i / f)) := by
    refine ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, 1, le_rfl, one_pos, one_pos, fun T f c ϖ hf _ _ _ h₁ h₂ h₃ ↦ ?_⟩⟩
    have hf₀ : 0 < f := one_pos.trans_le hf
    refine ((forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ one_pos 0).and (forSmall_outerLayerDecay T (by linarith only [h₁, h₂]) hf₀)).mono fun a C h n S _ _ _ ↦ ⟨fun i ↦ ?_, fun i hi ↦ ?_, h.2⟩
    · rw [S.hρ]
      exact (div_pos (h.1.1 (min i C.k) (min_le_right _ _)).2.2.2.2.1 hf₀).le
    · rw [S.hρ]
      change a.α₀ (min i C.k) / f = a.α₀ i / f
      rw [min_eq_left hi]
  refine (hker.and (forSmall_constants B (16 * Real.log B.L / B.rate) one_pos)).mono fun {K _ _ _ _ _ C n} S ⟨⟨h₀, h₁, h₂⟩, h₃⟩ ↦ ?_
  have hL₁ : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have hr : 0 < K.ν.rate := K.hνr ▸ B.hrate
  have hlog₀ : Real.log 4 ≤ Real.log C.L := Real.log_le_log (by norm_num) (by exact_mod_cast (show 4 ≤ 28 by norm_num).trans S.A.hL)
  have hlog : 16 * Real.log C.L ≤ K.ν.rate * (C.L : ℝ) ^ C.eM := by
    have k₁ := h₃.2.1
    rw [div_le_iff₀' B.hrate, ← S.hCL, ← K.hνr] at k₁
    refine k₁.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL₁ (S.heMc.trans ?_)) hr.le)
    have k₂ := C.eM₂_add_two_le
    omega
  have hp : 0 ≤ K.ν.rate * (C.L : ℝ) ^ C.eM := mul_nonneg hr.le (by positivity)
  have hlog₁ : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨h₀, by linarith only [hlog, hp], fun x y d hd ↦ ?_⟩
  have hsc (z : Site C.size) : (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc z ≤ n := by
    by_contra h
    have h' : z ∈ (S.A.h𝒳.chainNewSeq S.A.hL).Ω (n + 1) := (DomainSeq.mem_toDomSeq_Ω (S.A.h𝒳.chainNewSeq S.A.hL)).1 (((S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.mem_iff z (n + 1)).2 (by omega))
    rw [Label.AreSmallOld.chainNewSeq_Ω, chainNewΩ, ite_eq_right (by omega)] at h'
    exact Finset.notMem_empty z h'
  have k := h₂ (S.A.h𝒳.chainNewSeq S.A.hL) (δ := K.ν.rate / 8) (by linarith only [hr]) (by push_cast; linarith only [hlog, hlog₀, hlog₁, hp]) S.ℓ.ord_le x y (hsc x) (hsc y) d hd
  rw [Label.AreSmallOld.layerProfile, Label.AreSmallOld.layerProfile, h₁ _ ((hsc x).trans S.ℓ.ord_le), h₁ _ ((hsc y).trans S.ℓ.ord_le)]
  exact k

/-- **The source of the second link of an operation** (Core, the proof of `prop:chain-excess`, the source `S₂`): along the family and at the real centre it is at most the profile with the numbers `c_b` times a constant which is chosen before `c_b`,
and a constant times the decay from the boxes. -/
theorem forSmall_secondSource (B : OperationBase G) : ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦ ∀ (L : S.SecondLink) (x : Site C.size),
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, S.setting₂.linkSource K.ν.rate K.ν.βd S.realField (L.flow (y * Complex.I)).move (L.flow (y * Complex.I)).exponent x ≤ S.secondProfile x) ∧
      S.setting₂.linkSource K.ν.rate K.ν.βd S.realField L.𝒜c L.Ec x ≤ S.secondProfile x := by
  obtain ⟨W, hW⟩ : ∃ W : OperationConstants G B → ℝ, ∀ K, W K = (1 + K.ν.nearFactor B.L K.m.Cfl * (1 + K.m.Cl)) * K.cb + (K.m.C₂₈ + K.ν.nearFactor B.L K.m.Cfl * Real.exp (B.rate / 4)) * K.Cς := ⟨_, fun _ ↦ rfl⟩
  have hW₀ (K : OperationConstants G B) : 0 ≤ W K := by
    have h₁ : 0 ≤ K.ν.nearFactor B.L K.m.Cfl := FlowNumbers.nearFactor_nonneg K.hcol.nonneg
    have h₂ : 0 ≤ K.m.Cl := K.hlink.nonneg
    have h₃ : 0 ≤ K.m.C₂₈ := K.hm.2.2
    have h₄ : 0 ≤ K.Cς := K.hCς
    have h₅ : 0 < K.cb := K.hcb
    rw [hW]
    positivity
  refine ((forSmall_layerKernel B).and (forSmall_sizes B (δ := fun K ↦ 1 / (5120 * (W K + 1))) fun K ↦ one_div_pos.2 (mul_pos (by norm_num) (by linarith only [hW₀ K])))).mono
    fun {K _ _ _ _ _ C n} S ⟨⟨hρ, hlog, hprof⟩, ⟨_, _, hsz⟩⟩ L x ↦ ?_
  have hr : 0 < K.ν.rate := K.hνr ▸ B.hrate
  have hβ : K.ν.βd ∈ Set.Icc (0 : ℝ) 1 := K.hν.2.2.2.2 ▸ ⟨B.hβd.1.le, B.hβd.2.le⟩
  have hsc (z : Site C.size) : (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc z ≤ n := by
    by_contra h
    have h' : z ∈ (S.A.h𝒳.chainNewSeq S.A.hL).Ω (n + 1) := (DomainSeq.mem_toDomSeq_Ω (S.A.h𝒳.chainNewSeq S.A.hL)).1 (((S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.mem_iff z (n + 1)).2 (by omega))
    rw [Label.AreSmallOld.chainNewSeq_Ω, chainNewΩ, ite_eq_right (by omega)] at h'
    exact Finset.notMem_empty z h'
  have hsm (z : Site C.size) : ((1 + K.ν.nearFactor C.L K.m.Cfl * (1 + K.m.Cl)) * K.cb + (K.m.C₂₈ + K.ν.nearFactor C.L K.m.Cfl * Real.exp (K.ν.rate / 4)) * K.Cς) * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ z ≤ 1 / 5120 := by
    rw [S.hCL, K.hνr, ← hW K]
    have k₁ : S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ z ≤ 1 / (5120 * (W K + 1)) :=
      (mul_le_of_le_one_left (hρ _) (pow_le_one₀ (by norm_num) (by norm_num))).trans (hsz _ (hsc z)).1.2
    have hW₁ : 0 < W K + 1 := by linarith only [hW₀ K]
    calc W K * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ z ≤ (W K + 1) * (1 / (5120 * (W K + 1))) := mul_le_mul (by linarith only) k₁ (S.A.h𝒳.layerProfile_nonneg S.A.hL hρ z) hW₁.le
      _ = 1 / 5120 := by field_simp
  have hst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  have hg : S.A.IsPieceGeometry := (S.hv.chain 0 ⟨by norm_num, by norm_num⟩).geometry
  obtain ⟨-, -, hD₂₃, -, hc₂, -, -⟩ := hg.outerStageDomains (D := S.D) hst
  -- the bound at one member, or at the centre
  have key {𝔄 y₃ 𝒜 y₂ : Form1 N C.size} {A : S.ℓ.ChainArguments N} {Bf : FlowBase N C.toScales} {k₃ h υ g₂ k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {J : LinkArgument N C.toScales} {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
      (hO : S.A.h𝒳.IsSecondOutput S.A.hL S.A.𝔫 K.ν S.D.Y₃ S.D.Y₂ L.Zr S.centre S.ℓ.linkSupport K.m.Cfl K.m.Cl S.e₃ K.m.C₂₈ K.m.ϑcol K.m.ϑf K.m.ϑ K.m.cg K.m.Cβ S.t₀ S.τ₀ S.ς Bf 𝔄 A L.h₀ L.v₀ L.A₀ L.θ L.u₀ y₃ k₃ L.χ₂ J h 𝒜 E υ y₂ g₂ k₂)
      (hI : S.A.h𝒳.IsSecondInput S.A.hL S.A.𝔫 K.ν S.D.Y₃ S.D.Y₂ S.centre S.t₀ S.τ₀ S.ς Bf 𝔄 A y₃ k₃ J)
      (hP : S.A.h𝒳.HasProfile S.A.hL S.A.𝔫 K.ν.βd S.D.Y₃ S.D.Y₂ S.D.Y₁ S.centre S.Φ.ρ.ρ₀ K.cb 𝔄 A J k₂ L.χ₂ 𝒜) :
      S.setting₂.linkSource K.ν.rate K.ν.βd S.realField 𝒜 E x ≤ S.secondProfile x := by
    have hς₀ : 0 ≤ S.ς := by
      obtain ⟨m₃, m₂, -, k₁, k₂, -, k₃⟩ := hI.exists_le
      linarith only [k₁, k₂, k₃, S.ht₀, hI.base_nonneg]
    have k := hP.linkSource_le (E := E) hI.fluctuation_eq hO.firstConfig hO.source hO.chainLink.dataNorm_le hD₂₃ hc₂ K.hcol.nonneg K.hlink.nonneg K.hcb.le K.hm.2.2 K.hCς S.he₃.1 S.he₃.2 hς₀ S.hς hr hlog hβ hρ hprof hsm x
    refine k.trans (le_of_eq ?_)
    have hM : (C.M : ℝ) = (B.L : ℝ) ^ K.e := by
      rw [← S.hCL, ← S.hCe]
      exact_mod_cast (rfl : C.M = C.L ^ C.eM)
    rw [OperationFamily.secondProfile, OperationConstants.sourceFactor, OperationConstants.boxFactor, K.hνr, hM, S.hCL]
    congr 1
    ring
  exact ⟨fun y hy ↦ key (L.near y hy).self_of_nhds.1 (L.near y hy).self_of_nhds.2.1 (L.profile y hy), key L.output_centre L.input_centre L.profile_centre⟩

end CoreLean.WilsonLoop

end
