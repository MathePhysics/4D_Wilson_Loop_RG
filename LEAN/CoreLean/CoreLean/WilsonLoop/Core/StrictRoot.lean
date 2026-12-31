module

public import CoreLean.WilsonLoop.Core.MinimiserRoots
public import CoreLean.WilsonLoop.Core.JoinedPairs
public import CoreLean.WilsonLoop.Core.BoundaryMembership

@[expose] public section

/-!
# The pair of a root with the strict radii

Core, `prop:membership-background`: a gauge field of the class of the roots, with its own current, is a pair of the constructions with the radii `θρ` if its plaquettes and its currents are bounded by a
fixed fraction of the radii in the units of the layers, and if it has the gauges (E2).

* `strict_selfRoot`: the pair `(U, J(U))` is joined to real pairs within `𝔈_m(X; θρ)`.
* `strict_selfRoot_below`: the same at a scale `j ≤ m` on a smaller set; `hasRoom_self`: the pair has the room near the anchors of the relic regions.
* `PairData.move_zero`: the move by the form zero.
-/

open Set

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete RetainedGauge RetainedVariational RetainedSmallField LatticePaths BlockHolonomies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {ρ : StepRadii} {𝓡 : Set (Root S N)}

/-- **The explicit conditions of a gauge field with its own current**: the forms are zero, and the current is the third part of the second entry. The factors `d_i` of the layers are at least `1/16`. -/
theorem explicit_of_factor (hc : G.carrier ≤ G.complexified) (hρ : ρ.IsValid N S.L) {d τ : ℕ → ℝ} {m : ℕ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {X : Set (Tor (ellT S.L S.mT))}
    {U : Config N (SequenceAverages.N0 S)} (hU : ∀ μ x, U μ x ∈ G.carrier) (hreg : IsRegularIn hG S τ m Ω X U) (hτ : ∀ l ≤ m, 16 * ρ.CJ * τ l ≤ ρ.ρ₀ l) (hd16 : ∀ i ≤ m, 1 / 16 ≤ d i) :
    ExplicitConditions S G Q.βd Ω m X d ρ.ρ₀ ρ.ρ₁ ρ.CJ U (current (aC S) hG U) U 0 0 0 (current (aC S) hG U) := by
  have hz := G.lie_subset_lieC G.zero_mem_lie
  have hA : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, Ad W (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := fun W => map_zero (RelativeAverage.AdL W)
  have hCJ : 0 < ρ.CJ := zero_lt_one.trans_le hρ.one_le_CJ
  have hd : ∀ i ≤ m, 0 ≤ d i * (ρ.ρ₀ i / ρ.CJ) := fun i hi => mul_nonneg ((by norm_num : (0 : ℝ) ≤ 1 / 16).trans (hd16 i hi)) (div_nonneg (hρ.ρ₀_nonneg i) hCJ.le)
  have hd₁ : ∀ i ≤ m, 0 ≤ d i * ρ.ρ₁ i := fun i hi => mul_nonneg ((by norm_num : (0 : ℝ) ≤ 1 / 16).trans (hd16 i hi)) (hρ.ρ₁_nonneg i)
  have h1 : ∀ i ≤ m, τ i ≤ d i * (ρ.ρ₀ i / ρ.CJ) := fun i hi => by
    have h2 : τ i ≤ 1 / 16 * (ρ.ρ₀ i / ρ.CJ) := by
      rw [← mul_div_assoc, le_div_iff₀ hCJ]
      linarith only [hτ i hi]
    exact h2.trans (mul_le_mul_of_nonneg_right (hd16 i hi) (div_nonneg (hρ.ρ₀_nonneg i) hCJ.le))
  have h3 : ∀ i ≤ m, τ i ≤ d i * ρ.ρ₀ i := fun i hi =>
    (h1 i hi).trans (mul_le_mul_of_nonneg_left (div_le_self (hρ.ρ₀_nonneg i) hρ.one_le_CJ) ((by norm_num : (0 : ℝ) ≤ 1 / 16).trans (hd16 i hi)))
  have hp : ∀ i x, InLayer S Ω m i x → ∀ μ ν, μ ≠ ν → PlaqIn (RetainedSmallField.fineSet S X) μ ν x →
      hs ((CoreLean.plaq U μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ d i * ρ.ρ₀ i * (SequenceAverages.a0 S / sp S.L S.k i) ^ 2 := fun i x hx μ ν hμ hP =>
    (hreg.plaq i hx.le μ ν x hμ hx.mem hP).trans (mul_le_mul_of_nonneg_right (h3 i hx.le) (sq_nonneg _))
  exact {
    rep := fun μ x _ => by rw [Pi.zero_apply, Pi.zero_apply, smul_zero, expU_zero, one_mul]
    real_mem := hU
    pair_mem := fun μ x => hc (hU μ x)
    form_mem := fun _ _ _ => hz
    plaq_real := hp
    plaq_pair := hp
    form_sup := fun i x hx μ _ => by rw [Pi.zero_apply, Pi.zero_apply, norm_zero, mul_zero]; exact hd₁ i hx.le
    form_grad := fun i x hx μ ν _ => by
      rw [show Transports.gradU (aC S) U (0 : Form1 N (SequenceAverages.N0 S)) (μ, ν) x = 0 by simp [Transports.gradU, Dfw, Ad], norm_zero, mul_zero]
      exact hd₁ i hx.le
    K_mem := fun _ _ _ _ _ => hz
    ψ_mem := fun _ _ => hz
    p_mem := fun μ x _ => G.lie_subset_lieC (current_mem_lie hG (SequenceAverages.a0 S) hU μ x)
    K_skew := fun _ _ _ _ _ => neg_zero.symm
    second := fun μ x _ => by simp [Ds2, D0, Dfw, Dbw, hA]
    K_sup := fun i x hx μ ν _ _ => by simpa using hd i hx.le
    K_holder := fun i x hx μ ν x' γ _ _ _ _ _ => by simpa [hA] using hd i hx.le
    ψ_sup := fun i x hx _ => by simpa using hd i hx.le
    ψ_holder := fun i x hx x' γ _ _ _ _ => by simpa [hA] using hd i hx.le
    p_sup := fun i x hx μ hI => (hreg.current i hx.le μ x hx.mem hI).trans (h1 i hx.le) }

/-- The explicit conditions with the factors of the pairs of a step. -/
theorem explicit_self (hc : G.carrier ≤ G.complexified) (hρ : ρ.IsValid N S.L) {s : PairSize} {τ : ℕ → ℝ} {m : ℕ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {X : Set (Tor (ellT S.L S.mT))}
    {U : Config N (SequenceAverages.N0 S)} (hU : ∀ μ x, U μ x ∈ G.carrier) (hreg : IsRegularIn hG S τ m Ω X U) (hτ : ∀ l ≤ m, 16 * ρ.CJ * τ l ≤ ρ.ρ₀ l) :
    ExplicitConditions S G Q.βd Ω m X (ρ.factor s m) ρ.ρ₀ ρ.ρ₁ ρ.CJ U (current (aC S) hG U) U 0 0 0 (current (aC S) hG U) :=
  explicit_of_factor hc hρ hU hreg hτ fun _ hi => (hρ.factor_mem s hi).1

/-- **The room of a gauge field with its own current** near the anchors of the relic regions (`PairData.HasRoom`), at every scale `n'` of the later steps. -/
theorem hasRoom_self (hc : G.carrier ≤ G.complexified) (hρ : ρ.IsValid N S.L) {τ : ℕ → ℝ} {m : ℕ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {X : Set (Tor (ellT S.L S.mT))}
    {U : Config N (SequenceAverages.N0 S)} (hU : ∀ μ x, U μ x ∈ G.carrier) (hreg : IsRegularIn hG S τ m Ω X U) (hτ : ∀ l ≤ m, 16 * ρ.CJ * τ l ≤ ρ.ρ₀ l) (n' : ℕ) (Zs : Set (Tor (ellT S.L S.mT))) :
    PairData.HasRoom Q ρ n' (ρ.θ * ρ.β / 8) Zs (⟨m, Ω, X, U, current (aC S) hG U, U⟩ : PairData S N) := by
  refine ⟨0, 0, 0, _, explicit_of_factor hc hρ hU (hreg.mono le_rfl (fun _ _ => subset_rfl) inter_subset_left) hτ fun i _ => ?_⟩
  have h1 : ρ.β * (1 - (2⁻¹ : ℝ) ^ (m - i)) ≤ ρ.β := mul_le_of_le_one_right hρ.β_nonneg (sub_le_self _ (by positivity))
  have h2 : 3 / 4 ≤ layerFactor ρ.β m i := by
    show 3 / 4 ≤ 1 - ρ.β * (1 - (2⁻¹ : ℝ) ^ (m - i))
    linarith only [h1, hρ.β_le]
  have h3 := mul_le_mul hρ.half_le h2 (by norm_num) (by linarith only [hρ.half_le])
  have h4 : ρ.θ * ρ.β ≤ 1 * (1 / 4) := mul_le_mul hρ.lt_one.le hρ.β_le hρ.β_nonneg zero_le_one
  have h5 : ρ.θ * ρ.β / 8 * 2⁻¹ ^ (n' - i) ≤ ρ.θ * ρ.β / 8 :=
    mul_le_of_le_one_right (div_nonneg (mul_nonneg (by linarith only [hρ.half_le]) hρ.β_nonneg) (by norm_num)) (pow_le_one₀ (by norm_num) (by norm_num))
  linarith only [h3, h4, h5]

omit [NeZero N] in
/-- **The move of a pair by the form zero** is the pair on the set, at the scale, and with the domains of the move. -/
theorem PairData.move_zero (P : PairData S N) (j : ℕ) (Ω : ℕ → Set (Tor (ellT S.L S.mT))) (X : Set (Tor (ellT S.L S.mT))) : P.move hG j Ω X 0 0 = ⟨j, Ω, X, P.Ub, P.J, P.U⟩ := by
  have e1 : expMul (aC S) 0 P.Ub = P.Ub := funext fun μ => funext fun x => by
    change expU ((Complex.I * aC S) • (0 : Matrix (Fin N) (Fin N) ℂ)) * P.Ub μ x = P.Ub μ x
    rw [smul_zero, expU_zero, one_mul]
  have e0 : MovedPlaquette.move P.Ub (0 : Form1 N (SequenceAverages.N0 S)) (SequenceAverages.a0 S) = P.Ub := funext fun μ => funext fun x => by
    simp [MovedPlaquette.move, expU_zero]
  have e2 : movedSecond S hG P.Ub P.J 0 0 = P.J := funext fun μ => funext fun x => by
    rw [movedSecond_zero, e1, sub_self, add_zero]
  show (⟨j, Ω, X, MovedPlaquette.move P.Ub 0 (SequenceAverages.a0 S), movedSecond S hG P.Ub P.J 0 0, P.U⟩ : PairData S N) = _
  rw [e0, e2]

/-- **The pair of a root with the strict radii at a scale `j ≤ m`** (`prop:membership-background`): a gauge field `U` of the class of the roots, which is regular in the layers with the numbers `reg/16`, and in those of the smaller domains on the
set `X` with constants of at most `ρ₀/(16C_J)` and has the gauges (E2) there with the radii `θρ₀`, gives with its own current a pair which is joined to real pairs within `𝔈_j(X; θρ)`. -/
theorem strict_selfRoot_below (hc : G.carrier ≤ G.complexified) (hρ : ρ.IsValid N S.L) {τ : ℕ → ℝ} {m j : ℕ} {Ω Ω' : ℕ → Set (Tor (ellT S.L S.mT))} {X X' : Set (Tor (ellT S.L S.mT))}
    {U : Config N (SequenceAverages.N0 S)} (hr : selfRoot hG S m Ω' X' U ∈ 𝓡) (hb : IsBelow (selfRoot hG S m Ω' X' U).P j Ω X) (hU : ∀ μ x, U μ x ∈ G.carrier)
    (hUl : IsLayerRegular hG S ρ.Kreg (fun i => 1 / 16 * ρ.reg i) (selfRoot hG S m Ω' X' U).P)
    (hreg : IsRegularIn hG S τ j Ω X U) (hτ : ∀ l ≤ j, 16 * ρ.CJ * τ l ≤ ρ.ρ₀ l) (hgauge : LayerGauges S G Q.Br Ω j X (fun i => ρ.θ * ρ.ρ₀ i) U) :
    JoinedToReal G (formedSet Q ρ 𝓡 .strict) (⟨j, Ω, X, U, current (aC S) hG U, U⟩, ⟨0, 0, 0, current (aC S) hG U, 0⟩) := by
  have hE := explicit_self (Q := Q) (s := .strict) hc hρ hU hreg hτ
  have hJ := current_mem_lie hG (SequenceAverages.a0 S) hU
  have hform : Formed Q ρ 𝓡 (selfRoot hG S m Ω' X' U) false ⟨j, Ω, X, U, current (aC S) hG U, U⟩ ⟨j, Ω, X, U, current (aC S) hG U, U⟩ := .root hr hb
  exact .of_real ⟨⟨_, _, _, ⟨hform, ⟨hgauge, 0, 0, 0, _, hE⟩, ⟨0, 0, _, hE⟩⟩, Root.hasBaseForm_zero hρ rfl rfl (hUl.restrict hb)⟩, hE⟩ (fun μ x => ⟨hU μ x, hJ μ x⟩)
    ⟨fun _ _ _ => G.zero_mem_lie, fun _ _ _ _ _ => G.zero_mem_lie, fun _ _ => G.zero_mem_lie, fun μ x _ => hJ μ x, fun _ _ _ => G.zero_mem_lie⟩

/-- **The pair of a root with the strict radii** on its own set (`strict_selfRoot_below`). -/
theorem strict_selfRoot (hc : G.carrier ≤ G.complexified) (hρ : ρ.IsValid N S.L) {τ : ℕ → ℝ} {m : ℕ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {X : Set (Tor (ellT S.L S.mT))}
    {U : Config N (SequenceAverages.N0 S)} (hr : selfRoot hG S m Ω X U ∈ 𝓡) (h0 : Ω 0 = univ) (ha : ∀ i < m, Ω (i + 1) ⊆ Ω i) (hU : ∀ μ x, U μ x ∈ G.carrier)
    (hUl : IsLayerRegular hG S ρ.Kreg (fun i => 1 / 16 * ρ.reg i) (selfRoot hG S m Ω X U).P)
    (hreg : IsRegularIn hG S τ m Ω X U) (hτ : ∀ l ≤ m, 16 * ρ.CJ * τ l ≤ ρ.ρ₀ l) (hgauge : LayerGauges S G Q.Br Ω m X (fun i => ρ.θ * ρ.ρ₀ i) U) :
    JoinedToReal G (formedSet Q ρ 𝓡 .strict) (⟨m, Ω, X, U, current (aC S) hG U, U⟩, ⟨0, 0, 0, current (aC S) hG U, 0⟩) :=
  strict_selfRoot_below hc hρ hr ⟨le_rfl, h0, ha, fun _ _ => subset_rfl, subset_rfl⟩ hU hUl hreg hτ hgauge

end CoreLean.WilsonLoop

end
