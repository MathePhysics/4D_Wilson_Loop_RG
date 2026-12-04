import CoreLean.PropagatorsCorKernelFamilies
import CoreLean.PropagatorsCorVectorBounds

/-! Physical propagator inequalities at the common coefficients and decay rate. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge SFBounds SequenceOperators SmallFieldBlocks SmallFieldDecay
  Transports VecUnits PairConcrete CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "a₀" => SequenceAverages.a0 S
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1
local notation "spacing[" y "]" => (a₀ * aB S y)
local notation "weight[" r "," y "," p "]" => Real.exp (-(r * dB S y p))
local notation "GpD[" hG "," V "," ΩD "]" =>
  (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' ΩD))
local notation "Gs[" hG "," V "," ΩD "]" =>
  (GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' ΩD) (PairConcrete.aC_ne S))

/-- The scalar parts of clauses (iv), (v), and (vi), with the actual
physical gradient and source divergence and both choices of sign. -/
structure ScalarPhysicalPropagatorClaims {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ V : Config N (SequenceAverages.N0 S))
    (r β₀ ε B₀ Bβ B'₀ B'β : ℝ) : Prop where
  pointwise :
    ∀ (y p : Bp S) (x : Fine), x ∈ block[y] → ∀ (f : Form) (A : ℝ), 0 ≤ A →
      (∀ z, f z ∈ G.lieC) → (∀ z, z ∉ block[p] → f z = 0) → (∀ z, ‖f z‖ ≤ A) →
      let F := GpD[hG,V,ΩD]
      let E := B₀ * weight[r,y,p]
      ‖F f x‖ ≤ E * (spacing[y] ^ 2 * A) ∧
      (∀ b κ, ‖physicalScalarDifference S V b κ (F f) x‖ ≤ E * (spacing[y] * A)) ∧
      ‖Lap (a₀ : ℂ) V (F f) x‖ ≤ E * A
  sourcePointwise :
    ∀ (y p : Bp S) (x : Fine), x ∈ block[y] → ∀ (b d : Bool) (κ : Fin 4)
      (f : Fin 4 → Form) (A : ℝ), 0 ≤ A → (∀ ν z, f ν z ∈ G.lieC) → (∀ ν z, ‖f ν z‖ ≤ A) →
      let F := GpD[hG,V,ΩD]
      let g := physicalScalarDivergence S V d f
      ((∀ ν z, z ∉ block[p] → f ν z = 0) →
        ‖F g x‖ ≤ (B₀ * weight[r,y,p]) * (spacing[y] * A)) ∧
      ((∀ ν z, aB S p ≤ (Blocks.dinf z p.1 : ℝ) → f ν z = 0) → ∀ H : ℝ, 0 ≤ H →
        (∀ ν, holderNorm S.L (S.toDomSeq.sc p.1) U₀ ε (fun (_ : Unit) z => f ν z) ≤ H) →
        ‖physicalScalarDifference S V b κ (F g) x‖ ≤ (B'₀ * weight[r,y,p]) * (H + A))
  outputHolder :
    ∀ (y p : Bp S) (β : ℝ), 0 ≤ β → β ≤ β₀ → ∀ (ζ : Fine → ℝ) (Z₀ Zβ : ℝ),
      0 ≤ Z₀ → 0 ≤ Zβ → BlockHolderCutoff S y β ζ Z₀ Zβ →
      ∀ (b : Bool) (κ : Fin 4) (f : Form) (A : ℝ), 0 ≤ A →
        (∀ z, f z ∈ G.lieC) →
        (∀ z, aB S p ≤ (Blocks.dinf z p.1 : ℝ) → f z = 0) → (∀ z, ‖f z‖ ≤ A) →
        ScalarCutoffHolderBound U₀ V y β
          (fun x => (ζ x : ℂ) • physicalScalarDifference S V b κ (GpD[hG,V,ΩD] f) x)
          ((Bβ * weight[r,y,p]) * (spacing[y] * ((Z₀ + Zβ) * A)))
  sourceHolder :
    ∀ (y p : Bp S) (β : ℝ), 0 ≤ β → β ≤ β₀ → ∀ (ζ : Fine → ℝ) (Z₀ Zβ : ℝ),
      0 ≤ Z₀ → 0 ≤ Zβ → BlockHolderCutoff S y β ζ Z₀ Zβ →
      ∀ (b d : Bool) (κ : Fin 4) (f : Fin 4 → Form) (A : ℝ), 0 ≤ A →
        (∀ ν z, f ν z ∈ G.lieC) →
        (∀ ν z, aB S p ≤ (Blocks.dinf z p.1 : ℝ) → f ν z = 0) → (∀ ν z, ‖f ν z‖ ≤ A) →
        let g := GpD[hG,V,ΩD] (physicalScalarDivergence S V d f)
        let cut (v : Form) := fun x => (ζ x : ℂ) • v x
        ScalarCutoffHolderBound U₀ V y β (cut g)
          ((Bβ * weight[r,y,p]) * (spacing[y] * ((Z₀ + Zβ) * A))) ∧
        (β + ε ≤ 1 → ∀ H : ℝ, 0 ≤ H →
          (∀ ν, holderNorm S.L (S.toDomSeq.sc p.1) U₀ (β + ε) (fun (_ : Unit) z => f ν z) ≤ H) →
          ScalarCutoffHolderBound U₀ V y β (cut (physicalScalarDifference S V b κ g))
            ((B'β * weight[r,y,p]) * ((Z₀ + Zβ) * (H + A))))
  blockL2 :
    ∀ (y p : Bp S) (s t : Bool) (ζ : Fine → ℝ),
      let F := GpD[hG,V,ΩD]
      let D := physicalScalarDifference S V
      let div := physicalScalarDivergence S V
      let cut := hmulL ζ
      let out (g : Form) := physicalScalarBlockL2 y (cut g)
      let W := B₀ * weight[r,y,p]
      let admissible (f : Form) := (∀ z, f z ∈ G.lieC) ∧ (∀ z, z ∉ block[p] → f z = 0)
      (∀ f, admissible f →
        let E := ‖ζ‖ * physicalScalarBlockL2 p f
        out (F f) ≤ W * (spacing[y] ^ 2 * E) ∧
        physicalScalarFamilyBlockL2 y (fun κ => cut (D s κ (F f))) ≤ W * (spacing[y] * E) ∧
        physicalScalarFamilyBlockL2 y (fun q : Fin 4 × Fin 4 => cut (D s q.1 (D t q.2 (F f)))) ≤ W * E) ∧
      (∀ f : Fin 4 → Form, (∀ ν, admissible (f ν)) →
        let E := ‖ζ‖ * physicalScalarFamilyBlockL2 p f
        out (F (div t f)) ≤ W * (spacing[y] * E) ∧
        physicalScalarFamilyBlockL2 y (fun κ => cut (D s κ (F (div t f)))) ≤ W * E) ∧
      (∀ f : Fin 4 → Fin 4 → Form, (∀ κ ν, admissible (f κ ν)) →
        out (F (div s (fun κ => div t (f κ)))) ≤
          W * (‖ζ‖ * physicalScalarFamilyBlockL2 p (fun q : Fin 4 × Fin 4 => f q.1 q.2)))

private theorem weight_mul_le (y p : Bp S) {r r' c C : ℝ}
    (hr : r ≤ r') (hc : c ≤ C) (hC : 0 ≤ C) : c * weight[r',y,p] ≤ C * weight[r,y,p] :=
  mul_le_mul hc (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right hr (S.dF_nonneg y.1 p.1)))) (Real.exp_pos _).le hC

omit [NeZero N] in
private theorem cutoff_holder_mono {U₀ V : Config N (SequenceAverages.N0 S)} {y : Bp S}
    {β B C : ℝ} {f : Form} (h : ScalarCutoffHolderBound U₀ V y β f B) (hle : B ≤ C) :
    ScalarCutoffHolderBound U₀ V y β f C :=
  ⟨h.1.trans hle, h.2.trans (mul_le_mul_of_nonneg_left hle
    (Real.rpow_nonneg (mul_nonneg (SequenceAverages.a0_pos S).le (aB_pos S y).le) _))⟩

set_option maxHeartbeats 1800000 in
-- Elaborate all three scalar norms using the same local operator definitions.
theorem scalar_physical_propagator_estimates
    {G : GaugeGroup N} (hG : G.LieInput) (U₀ V : Config N (SequenceAverages.N0 S))
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
    (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM) (hM₃ : 3 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    {δ r B_sf B C_w β₀ ε B₁ B₂ C B₀ Bβ B'₀ B'β : ℝ}
    (hr : r ≤ δ / 2) (hε : ε ≤ 1) (hC_w : 0 ≤ C_w) (hSf : 0 ≤ B_sf) (hB : 0 ≤ B)
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hC : 0 ≤ C)
    (hB₀sf : 96 * B_sf ≤ B₀) (hB₀ : 1536 * B ≤ B₀)
    (hBβ : 384 * B₁ ≤ Bβ) (hB'₀ : 384 * C ≤ B'₀) (hB'β : 384 * B₂ ≤ B'β)
    (hseries : RetainedWalkSeriesClaims S.L S hG hM hR hme heM hD V δ B_sf C_w)
    (hP : ScalarWalkPlainPointwiseClaims hM hR hme heM hD V C_w B_sf B (δ / 2))
    (hL : ScalarWalkL2Claims hM hR hme heM hD V C_w B δ)
    (hH : ScalarWalkFullHolderClaims hM hR hme heM hD U₀ V β₀ ε C_w B₁ B₂ (δ / 2))
    (hMix : ScalarWalkMixedPointwiseClaims hM hR hme heM hD U₀ V ε C_w C (δ / 2) 1)
    (hV : ∀ μ x, V μ x ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S V y x ∈ G.complexified) :
    ScalarPhysicalPropagatorClaims hG ΩD U₀ V r β₀ ε B₀ Bβ B'₀ B'β := by
  have hs (y : Bp S) : 0 ≤ spacing[y] :=
    mul_nonneg (SequenceAverages.a0_pos S).le (aB_pos S y).le
  have hB₀n : 0 ≤ B₀ := (by positivity : 0 ≤ 96 * B_sf).trans hB₀sf
  have hvalue (y p : Bp S) := weight_mul_le y p hr hB₀sf hB₀n
  have hplain (y p : Bp S) := weight_mul_le y p hr (show 96 * B ≤ B₀ by linarith) hB₀n
  have hsource (y p : Bp S) := weight_mul_le y p hr (show 384 * B ≤ B₀ by linarith) hB₀n
  have hmixed (y p : Bp S) := weight_mul_le y p hr hB'₀ ((by positivity : 0 ≤ 384 * C).trans hB'₀)
  have hβplain (y p : Bp S) := weight_mul_le y p hr
    (show 96 * B₁ ≤ Bβ by linarith) ((by positivity : 0 ≤ 384 * B₁).trans hBβ)
  have hβsource (y p : Bp S) := weight_mul_le y p hr hBβ ((by positivity : 0 ≤ 384 * B₁).trans hBβ)
  have hβmixed (y p : Bp S) := weight_mul_le y p hr hB'β ((by positivity : 0 ≤ 384 * B₂).trans hB'β)
  constructor
  · intro y p x hx f A hA hfG hf hfA F E
    obtain ⟨h₀, h₁, _, hΔ⟩ := retained_scalar_propagator_pointwise hG V hM hR hme heM hM₃ hD
      hC_w hSf hB hseries hP hV hW y p f hfG hA hf hfA hx
    refine ⟨?_, fun b κ => ?_, ?_⟩
    · exact (by simpa only [mul_assoc, mul_left_comm, mul_comm] using h₀ :
        ‖F f x‖ ≤ (96 * B_sf * weight[δ / 2,y,p]) * (spacing[y] ^ 2 * A)).trans
        (mul_le_mul_of_nonneg_right (hvalue y p) (by positivity))
    · exact (by simpa only [mul_assoc, mul_left_comm, mul_comm] using h₁ b κ :
        ‖physicalScalarDifference S V b κ (F f) x‖ ≤
          (96 * B * weight[δ / 2,y,p]) * (spacing[y] * A)).trans
        (mul_le_mul_of_nonneg_right (hplain y p) (mul_nonneg (hs y) hA))
    · exact (by simpa only [mul_assoc] using hΔ :
        ‖Lap (a₀ : ℂ) V (F f) x‖ ≤ (96 * B * weight[δ / 2,y,p]) * A).trans
        (mul_le_mul_of_nonneg_right (hplain y p) hA)
  · intro y p x hx b d κ f A hA hfG hfA F g
    obtain ⟨h₁, h₂⟩ := retained_scalar_propagator_source_pointwise hG U₀ V hM hR hme heM hM₃
      hD hC_w hSf hB hC hseries hP hMix hV hW y p b d κ f hfG hA hfA hx
    constructor
    · intro hf
      refine (h₁ hf).trans ?_
      calc
        _ = (384 * B * weight[δ / 2,y,p]) * (spacing[y] * A) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hsource y p) (mul_nonneg (hs y) hA)
    · intro hf H hHf hfH
      refine (h₂ hf le_rfl hε hHf hfH).trans ?_
      calc
        _ = (384 * C * weight[δ / 2,y,p]) * (H + A) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hmixed y p) (add_nonneg hHf hA)
  · intro y p β hβ hβ₀ ζ Z₀ Zβ hZ₀ hZβ hζ b κ f A hA hfG hf hfA
    have h := (retained_scalar_propagator_cutoff_holder hG U₀ V hM hR hme heM hM₃ hD
      hC_w hB₁ hseries hH hV hW y p β hβ hβ₀ ζ hZ₀ hZβ hζ b b κ κ f hfG hA hf hfA).1
    refine cutoff_holder_mono h ?_
    calc
      _ = (96 * B₁ * weight[δ / 2,y,p]) * (spacing[y] * ((Z₀ + Zβ) * A)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hβplain y p)
        (mul_nonneg (hs y) (mul_nonneg (add_nonneg hZ₀ hZβ) hA))
  · intro y p β hβ hβ₀ ζ Z₀ Zβ hZ₀ hZβ hζ b d κ f A hA hfG hf hfA g cut
    obtain ⟨h₁, h₂⟩ := retained_scalar_propagator_source_cutoff_holder hG U₀ V hM hR hme heM hM₃ hD
      hC_w hB₁ hseries hH hV hW y p β hβ hβ₀ ζ hZ₀ hZβ hζ b d κ f hfG hA hf hfA
    refine ⟨cutoff_holder_mono h₁ ?_, ?_⟩
    · calc
        _ = (384 * B₁ * weight[δ / 2,y,p]) * (spacing[y] * ((Z₀ + Zβ) * A)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hβsource y p)
          (mul_nonneg (hs y) (mul_nonneg (add_nonneg hZ₀ hZβ) hA))
    · intro hβε H hHf hfH
      refine cutoff_holder_mono (h₂ hB₂ hβε hHf hfH) ?_
      calc
        _ = (384 * B₂ * weight[δ / 2,y,p]) * ((Z₀ + Zβ) * (H + A)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hβmixed y p) (by positivity)
  · intro y p s t ζ F D div cut out W admissible
    obtain ⟨hOut, hSource, hSecond⟩ := retained_scalar_propagator_family_block_L2 hG V hM hR hme
      heM hM₃ hD hC_w hB hseries hL hV hW y p s t ζ
    have hScale (j : ℝ) (hj : 0 ≤ j) (hj' : j ≤ 16) (n k : ℝ) (hn : 0 ≤ n) (hk : 0 ≤ k) :
        j * (k * (‖ζ‖ * (96 * B * weight[δ / 2,y,p]) * n)) ≤ W * (k * (‖ζ‖ * n)) := by
      calc
        _ = ((j * (96 * B)) * weight[δ / 2,y,p]) * (k * (‖ζ‖ * n)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (weight_mul_le y p hr (by
            have h := mul_le_mul_of_nonneg_right hj' (show 0 ≤ 96 * B by positivity)
            exact (h.trans_eq (by ring : 16 * (96 * B) = 1536 * B)).trans hB₀) hB₀n)
          (by positivity)
    have hn (f : Form) : 0 ≤ physicalScalarBlockL2 p f :=
      mul_nonneg (sq_nonneg _) (nrm2_nonneg S f p)
    refine ⟨?_, ?_, ?_⟩
    · intro f hf E
      obtain ⟨h₀, h₁, h₂⟩ := hOut f hf
      refine ⟨h₀.trans ?_, h₁.trans ?_, h₂.trans ?_⟩
      · simpa only [one_mul] using hScale 1 (by norm_num) (by norm_num) _ _ (hn f) (sq_nonneg _)
      · exact hScale 2 (by norm_num) (by norm_num) _ _ (hn f) (hs y)
      · simpa only [one_mul] using hScale 4 (by norm_num) (by norm_num) _ 1 (hn f) (by norm_num)
    · intro f hf E
      obtain ⟨h₁, h₂⟩ := hSource f hf
      refine ⟨h₁.trans ?_, h₂.trans ?_⟩
      · exact hScale 4 (by norm_num) (by norm_num) _ _ (Real.sqrt_nonneg _) (hs y)
      · simpa only [one_mul] using hScale 8 (by norm_num) (by norm_num)
          (physicalScalarFamilyBlockL2 p f) 1 (Real.sqrt_nonneg _) (by norm_num)
    · intro f hf
      refine (hSecond f hf).trans ?_
      simpa only [one_mul] using hScale 16 (by norm_num) (by norm_num)
        (physicalScalarFamilyBlockL2 p (fun q : Fin 4 × Fin 4 => f q.1 q.2)) 1 (Real.sqrt_nonneg _) (by norm_num)

/-- Physical vector block bounds with supported cutoffs and signed
differences at both ends. -/
def VectorPhysicalBlockL2Claims {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (r B₀ : ℝ) : Prop :=
  ∀ (y p : Bp S) (s t : Bool) (ζ : Fine → ℝ), (∀ z, z ∉ block[y] → ζ z = 0) →
    let F := Gs[hG,V,ΩD]
    let D (b : Bool) := vectorSignedDiff b (a₀ : ℂ) V
    let div (b : Bool) := physicalVectorDivergence b (a₀ : ℂ) V
    let cut := HL ζ
    let out (g : Forms) := physicalVectorL2 (cut g)
    let W := B₀ * weight[r,y,p]
    let supported := SuppIn (N := N) (↑block[p] : Set Fine)
    (∀ J, supported J →
      let E := ‖ζ‖ * physicalVectorL2 J
      out (F J) ≤ W * (spacing[y] ^ 2 * E) ∧
      physicalVectorFamilyL2 (fun κ => cut (D s κ (F J))) ≤ W * (spacing[y] * E) ∧
      physicalVectorFamilyL2 (fun q : Fin 4 × Fin 4 => cut (D s q.1 (D t q.2 (F J)))) ≤ W * E) ∧
    (∀ J : Fin 4 → Forms, (∀ ν, supported (J ν)) →
      let E := ‖ζ‖ * physicalVectorFamilyL2 J
      out (F (div t J)) ≤ W * (spacing[y] * E) ∧
      physicalVectorFamilyL2 (fun κ => cut (D s κ (F (div t J)))) ≤ W * E) ∧
    (∀ J : Fin 4 → Fin 4 → Forms, (∀ κ ν, supported (J κ ν)) →
      out (F (div s (fun κ => div t (J κ)))) ≤
        W * (‖ζ‖ * physicalVectorFamilyL2 (fun q : Fin 4 × Fin 4 => J q.1 q.2)))

set_option maxHeartbeats 1000000 in
-- Assemble the two contracted source families in the same physical norm.
/-- Apply the physical cutoff and sum the directional vector block estimates. -/
theorem vector_physical_propagator_block_l2
    {G : GaugeGroup N} (hG : G.LieInput) (V : Config N (SequenceAverages.N0 S))
    {ΩD : Set (Tor (ellT S.L S.mT))} {r C B₀ : ℝ}
    (hC : 0 ≤ C) (hC₀ : 16 * C ≤ B₀) (hL : VectorWalkL2Claims S hG ΩD V C r) :
    VectorPhysicalBlockL2Claims hG ΩD V r B₀ := by
  have hB₀ : 0 ≤ B₀ := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hC).trans hC₀
  have hs (y : Bp S) : 0 ≤ spacing[y] :=
    mul_nonneg (SequenceAverages.a0_pos S).le (aB_pos S y).le
  intro y p s t ζ hζ F D div cut out W supported
  have hζ₀ : 0 ≤ ‖ζ‖ := norm_nonneg ζ
  have hζZ (z : Fine) (_ : z ∈ block[y]) : |ζ z| ≤ ‖ζ‖ := by
    simpa only [← Real.norm_eq_abs] using norm_le_pi_norm ζ z
  have hNorm (J : Forms) : 0 ≤ physicalVectorL2 J :=
    mul_nonneg (sq_nonneg _) (n2_nonneg J)
  have rescale (j : ℝ) (hj : j ≤ 16) (n k : ℝ) (hn : 0 ≤ n) (hk : 0 ≤ k) :
      j * (k * (‖ζ‖ * (C * weight[r,y,p]) * n)) ≤ W * (k * (‖ζ‖ * n)) := by
    calc
      _ = ((j * C) * weight[r,y,p]) * (k * (‖ζ‖ * n)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (weight_mul_le y p le_rfl
        ((mul_le_mul_of_nonneg_right hj hC).trans hC₀) hB₀) (by positivity)
  obtain ⟨hSrc, h₂Src⟩ := retained_vector_propagator_source_L2 hG V hC hL y p ζ hζ₀ hζ hζZ s t
  refine ⟨?_, ?_, ?_⟩
  · intro J hJ E
    obtain ⟨h₀, h₁, h₂⟩ := retained_vector_propagator_output_L2 hG V hC hL y p ζ hζ₀ hζ hζZ J hJ s t
    refine ⟨h₀.trans ?_, h₁.trans ?_, h₂.trans ?_⟩
    · simpa only [one_mul] using rescale 1 (by norm_num) _ _ (hNorm J) (sq_nonneg spacing[y])
    · exact rescale 2 (by norm_num) _ _ (hNorm J) (hs y)
    · simpa only [one_mul] using rescale 4 (by norm_num) _ 1 (hNorm J) (by norm_num)
  · intro J hJ E
    obtain ⟨h₁, h₂⟩ := hSrc J hJ
    refine ⟨h₁.trans ?_, h₂.trans ?_⟩
    · simpa only [mul_assoc] using rescale 4 (by norm_num)
        (physicalVectorFamilyL2 J) spacing[y] (Real.sqrt_nonneg _) (hs y)
    · simpa only [one_mul] using rescale 8 (by norm_num)
        (physicalVectorFamilyL2 J) 1 (Real.sqrt_nonneg _) (by norm_num)
  · intro J hJ
    refine (h₂Src J hJ).trans ?_
    simpa only [one_mul] using rescale 16 (by norm_num)
      (physicalVectorFamilyL2 (fun q : Fin 4 × Fin 4 => J q.1 q.2)) 1
      (Real.sqrt_nonneg _) (by norm_num)

/-- Clause (viii) with the same physical rate and coefficients as the
scalar bounds, including the contracted derivatives of vector families. -/
structure VectorPhysicalPropagatorClaims {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ V : Config N (SequenceAverages.N0 S))
    (r β₀ ε B₀ Bβ B'₀ B'β : ℝ) : Prop where
  pointwise :
    ∀ (y p : Bp S) (x : Fine), x ∈ block[y] → ∀ (b : Bool) (i κ : Fin 4)
      (J : Forms) (A : ℝ), 0 ≤ A → (∀ j z, ‖J j z‖ ≤ A) →
      SuppIn (↑block[p] : Set Fine) J →
      let F := Gs[hG,V,ΩD]
      let E := B₀ * weight[r,y,p]
      ‖F J i x‖ ≤ E * (spacing[y] ^ 2 * A) ∧
      ‖vectorSignedDiff b (a₀ : ℂ) V κ (F J) i x‖ ≤ E * (spacing[y] * A) ∧
      ‖Lap (a₀ : ℂ) V (F J i) x‖ ≤ E * A
  sourcePointwise :
    ∀ (y p : Bp S) (x : Fine), x ∈ block[y] → ∀ (b d : Bool) (i κ : Fin 4)
      (J : Fin 4 → Forms) (A : ℝ), 0 ≤ A → (∀ ν j z, ‖J ν j z‖ ≤ A) →
      let g := Gs[hG,V,ΩD] (physicalVectorDivergence d (a₀ : ℂ) V J)
      ((∀ ν, SuppIn (↑block[p] : Set Fine) (J ν)) →
        ‖g i x‖ ≤ (B₀ * weight[r,y,p]) * (spacing[y] * A)) ∧
      ((∀ ν j z, aB S p ≤ (Blocks.dinf z p.1 : ℝ) → J ν j z = 0) → ∀ H : ℝ, 0 ≤ H →
        (∀ ν j, holderNorm S.L (S.toDomSeq.sc p.1) U₀ ε (fun (_ : Unit) z => J ν j z) ≤ H) →
        ‖vectorSignedDiff b (a₀ : ℂ) V κ g i x‖ ≤ (B'₀ * weight[r,y,p]) * (H + A))
  outputHolder :
    ∀ (y p : Bp S) (β : ℝ), 0 ≤ β → β ≤ β₀ → ∀ (ζ : Fine → ℝ) (Z₀ Zβ : ℝ),
      0 ≤ Z₀ → 0 ≤ Zβ → BlockHolderCutoff S y β ζ Z₀ Zβ →
      ∀ (b : Bool) (i κ : Fin 4) (J : Forms) (A : ℝ), 0 ≤ A →
        (∀ j z, aB S p ≤ (Blocks.dinf z p.1 : ℝ) → J j z = 0) → (∀ j z, ‖J j z‖ ≤ A) →
        ScalarCutoffHolderBound U₀ V y β
          (fun x => (ζ x : ℂ) • vectorSignedDiff b (a₀ : ℂ) V κ (Gs[hG,V,ΩD] J) i x)
          ((Bβ * weight[r,y,p]) * (spacing[y] * ((Z₀ + Zβ) * A)))
  sourceHolder :
    ∀ (y p : Bp S) (β : ℝ), 0 ≤ β → β ≤ β₀ → ∀ (ζ : Fine → ℝ) (Z₀ Zβ : ℝ),
      0 ≤ Z₀ → 0 ≤ Zβ → BlockHolderCutoff S y β ζ Z₀ Zβ →
      ∀ (b d : Bool) (i κ : Fin 4) (J : Fin 4 → Forms) (A : ℝ), 0 ≤ A →
        (∀ ν j z, aB S p ≤ (Blocks.dinf z p.1 : ℝ) → J ν j z = 0) → (∀ ν j z, ‖J ν j z‖ ≤ A) →
        let g := Gs[hG,V,ΩD] (physicalVectorDivergence d (a₀ : ℂ) V J)
        let cut (v : Forms) := fun x => (ζ x : ℂ) • v i x
        ScalarCutoffHolderBound U₀ V y β (cut g)
          ((Bβ * weight[r,y,p]) * (spacing[y] * ((Z₀ + Zβ) * A))) ∧
        (β + ε ≤ 1 → ∀ H : ℝ, 0 ≤ H →
          (∀ ν j, holderNorm S.L (S.toDomSeq.sc p.1) U₀ (β + ε) (fun (_ : Unit) z => J ν j z) ≤ H) →
          ScalarCutoffHolderBound U₀ V y β (cut (vectorSignedDiff b (a₀ : ℂ) V κ g))
            ((B'β * weight[r,y,p]) * ((Z₀ + Zβ) * (H + A))))
  blockL2 : VectorPhysicalBlockL2Claims hG ΩD V r B₀

set_option maxHeartbeats 1800000 in
-- Elaborate the common vector estimates, including nested family norms.
theorem vector_physical_propagator_estimates
    {G : GaugeGroup N} (hG : G.LieInput) (U₀ V : Config N (SequenceAverages.N0 S))
    {ΩD : Set (Tor (ellT S.L S.mT))} {r β₀ ε C H C' H' B₀ Bβ B'₀ B'β : ℝ}
    (hC : 0 ≤ C) (hC₀ : 16 * C ≤ B₀) (hHβ : 4 * H ≤ Bβ) (hBβ : 0 ≤ Bβ)
    (hC'₀ : 4 * C' ≤ B'₀) (hH'β : 4 * H' ≤ B'β)
    (hP : VectorWalkPointwiseClaims S hG ΩD U₀ V ε C C' r)
    (hL : VectorWalkL2Claims S hG ΩD V C r)
    (hH : VectorWalkFullHolderClaims S hG ΩD U₀ V β₀ ε H H' r) :
    VectorPhysicalPropagatorClaims hG ΩD U₀ V r β₀ ε B₀ Bβ B'₀ B'β := by
  have hs (y : Bp S) : 0 ≤ spacing[y] :=
    mul_nonneg (SequenceAverages.a0_pos S).le (aB_pos S y).le
  have hScale (y p : Bp S) {C B k : ℝ} (hCB : C ≤ B) (hk : 0 ≤ k) :
      (C * weight[r,y,p]) * k ≤ (B * weight[r,y,p]) * k :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCB (Real.exp_pos _).le) hk
  have hCn : C ≤ B₀ := by linarith
  have hCb : 4 * C ≤ B₀ := by linarith
  have hHn : H ≤ Bβ := by linarith
  constructor
  · intro y p x hx b i κ J A hA hJA hJ F E
    obtain ⟨h₀, h₁, hΔ⟩ := (retained_vector_propagator_pointwise hG U₀ V hP y p hx b b i κ).1
      J A hA hJA hJ
    refine ⟨?_, ?_, ?_⟩
    · exact (by simpa only [mul_assoc, mul_left_comm, mul_comm] using h₀ :
        ‖F J i x‖ ≤ (C * weight[r,y,p]) * (spacing[y] ^ 2 * A)).trans
        (hScale y p hCn (mul_nonneg (sq_nonneg _) hA))
    · exact (by simpa only [mul_assoc, mul_left_comm, mul_comm] using h₁ :
        ‖vectorSignedDiff b (a₀ : ℂ) V κ (F J) i x‖ ≤
          (C * weight[r,y,p]) * (spacing[y] * A)).trans (hScale y p hCn (mul_nonneg (hs y) hA))
    · exact hΔ.trans (hScale y p hCn hA)
  · intro y p x hx b d i κ J A hA hJA g
    obtain ⟨h₁, h₂⟩ := (retained_vector_propagator_pointwise hG U₀ V hP y p hx b d i κ).2 J A hA hJA
    constructor
    · intro hJ
      refine (h₁ hJ).trans ?_
      calc
        _ = (4 * C * weight[r,y,p]) * (spacing[y] * A) := by ring
        _ ≤ _ := hScale y p hCb (mul_nonneg (hs y) hA)
    · intro hJ M hM hJM
      refine (h₂ hJ M hM hJM).trans ?_
      calc
        _ = (4 * C' * weight[r,y,p]) * (M + A) := by ring
        _ ≤ _ := hScale y p hC'₀ (add_nonneg hM hA)
  · intro y p β hβ hβ₀ ζ Z₀ Zβ hZ₀ hZβ hζ b i κ J A hA hJ hJA
    have h := (retained_vector_propagator_cutoff_holder hG U₀ V hH y p β hβ hβ₀ ζ hZ₀ hZβ hζ b b i κ).1
      J A hA hJA hJ
    refine cutoff_holder_mono h ?_
    calc
      _ = (H * weight[r,y,p]) * (spacing[y] * ((Z₀ + Zβ) * A)) := by ring
      _ ≤ _ := hScale y p hHn (mul_nonneg (hs y) (mul_nonneg (add_nonneg hZ₀ hZβ) hA))
  · intro y p β hβ hβ₀ ζ Z₀ Zβ hZ₀ hZβ hζ b d i κ J A hA hJ hJA g cut
    obtain ⟨h₁, h₂⟩ := (retained_vector_propagator_cutoff_holder hG U₀ V hH y p β hβ hβ₀
      ζ hZ₀ hZβ hζ b d i κ).2 J A hA hJA hJ
    refine ⟨cutoff_holder_mono h₁ ?_, ?_⟩
    · calc
        _ = (4 * H * weight[r,y,p]) * (spacing[y] * ((Z₀ + Zβ) * A)) := by ring
        _ ≤ _ := hScale y p hHβ (mul_nonneg (hs y) (mul_nonneg (add_nonneg hZ₀ hZβ) hA))
    · intro hβε M hM hJM
      refine cutoff_holder_mono (h₂ hβε M hM hJM) ?_
      calc
        _ = (4 * H' * weight[r,y,p]) * ((Z₀ + Zβ) * (M + A)) := by ring
        _ ≤ _ := hScale y p hH'β (mul_nonneg (add_nonneg hZ₀ hZβ) (add_nonneg hM hA))
  · exact vector_physical_propagator_block_l2 hG V hC hC₀ hL

/-- The common statement of the propagator bounds (iv)–(viii). -/
structure PhysicalPropagatorBounds {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ V : Config N (SequenceAverages.N0 S))
    (r β₀ ε B₀ Bβ B'₀ B'β : ℝ) : Prop where
  scalar : ScalarPhysicalPropagatorClaims hG ΩD U₀ V r β₀ ε B₀ Bβ B'₀ B'β
  projection : RetainedProjectionKernelClaims hG V ΩD r B₀
  vector : VectorPhysicalPropagatorClaims hG ΩD U₀ V r β₀ ε B₀ Bβ B'₀ B'β

/-- The three operators inverted in clause (i) on their retained spaces. -/
def RetainedPropagatorInvertible {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) : Prop :=
  let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), V, 0, 1, S.ef ⁻¹' ΩD⟩
  SequenceSymmetry.UnitG' S hG d ∧ UnitMD S hG d ∧
    IsUnit (ckern (piF1 hG d.ΩD) (DeltaAD S hG d.inN d.log V 1 d.ΩD (aC_ne S)))

set_option maxHeartbeats 2400000 in
-- The walk theorem supplies every operator on the same retained configuration.
/-- The wide-field case of (iv)–(viii), with the estimates on the
physical operators and one choice of rate, thresholds and coefficients. -/
theorem physical_propagator_bounds_of_wide_regular (R : SeqDom) (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ))
    {Cn a_sf δ_base B_base : ℝ} (hCn : 1 ≤ Cn) (ha_sf : 0 < a_sf) (hδ_base : 0 < δ_base) :
    ∃ mW : ℕ, ∃ aW r B₀ : ℝ, 0 < aW ∧ aW ≤ a_sf ∧ 0 < r ∧ r ≤ δ_base ∧
      0 ≤ B₀ ∧ B_base ≤ B₀ ∧
      ∀ β₀ : ℝ, 0 ≤ β₀ → β₀ < 1 → ∃ Bβ : ℝ, 0 ≤ Bβ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ B'₀ B'β : ℝ, 0 ≤ B'₀ ∧ 0 ≤ B'β ∧
      ∀ S : SeqDom, S.L = R.L → mW ≤ S.mM → 21 * S.L ≤ S.R →
        10 * S.L ^ S.mM < S.L ^ S.mT →
        ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R),
        ∀ {ΩD : Set (Tor (ellT S.L S.mT))}, GridDirichlet S hM hR ΩD →
          WideDom S (S.ef ⁻¹' ΩD) →
        ∀ (U₀ : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
          LatticeKappa.IsGField G U₀ →
          S.toDomSeq.RegWide G S.mM U₀ α₀ (dirichletRegularSites S ΩD) →
        ∀ (A : Form1 N (SequenceAverages.N0 S)),
          (∀ μ x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A μ x ∈ G.lieC) →
        ∀ α₁ : ℝ, 0 ≤ α₁ → RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U₀ A α₁ →
          (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ aW →
        let V := AverageHolo.moveC U₀ (truncD S (S.ef ⁻¹' ΩD) A)
        RetainedPropagatorInvertible hG ΩD V ∧
        PhysicalPropagatorBounds hG ΩD U₀ V r β₀ ε B₀ Bβ B'₀ B'β := by
  obtain ⟨mW, aW, δ, B₀, B_sf, B, C_w, B_G₀, haW, ha, hδ, hδbase, hBase, hSf, hB, hC_w,
    hB₀sf, hB₀, hG₀n, hG₀, hW⟩ :=
    retained_propagator_wide_bounds R G hGc hG hconn (B_base := B_base) hCn ha_sf hδ_base
  let r := δ / 2 ^ (15 : ℕ)
  have hr : 0 < r := div_pos hδ (by norm_num)
  have hrδ : r ≤ δ / 2 := by dsimp only [r]; linarith only [hδ]
  refine ⟨mW, aW, r, B₀, haW, ha, hr, hrδ.trans (by linarith only [hδ, hδbase]),
    (by positivity : 0 ≤ 96 * B_sf).trans hB₀sf, hBase.trans (by linarith only [hSf, hB₀sf]), ?_⟩
  intro β₀ hβ₀ hβ₁
  obtain ⟨Bβ, B₁, B_G, hB₁, hBβ, hGβ, hε⟩ := hW β₀ hβ₀ hβ₁
  have hBβn : 0 ≤ Bβ := (by positivity : 0 ≤ 384 * B₁).trans hBβ
  refine ⟨Bβ, hBβn, ?_⟩
  intro ε hε₀ hε₁
  obtain ⟨B'₀, B'β, C, B₂, B'_G₀, B'_G, hC, hB₂, hB'₀, hG'₀, hB'β, hG'β, hConfig⟩ :=
    hε ε hε₀ hε₁
  refine ⟨B'₀, B'β, (by positivity : 0 ≤ 384 * C).trans hB'₀,
    (by positivity : 0 ≤ 384 * B₂).trans hB'β, ?_⟩
  intro S hSL hmW hR₂₁ hTor hM hR ΩD hD hWide U₀ α₀ hα₀ hU₀ hReg A hAc α₁ hα₁ hA hSmall V
  obtain ⟨hProj, hVecP, hVecL, hVecH, hV, hTransport, e, m', hme, heM, hM₃,
    hseries, hPlain, hL2, hHolder, hMix⟩ :=
    hConfig S hSL hmW hR₂₁ hTor hM hR hD hWide U₀ α₀ hα₀ hU₀ hReg A hAc α₁ hα₁ hA hSmall
  refine ⟨hseries.units, ?_⟩
  exact ⟨scalar_physical_propagator_estimates hG U₀ V hM hR hme heM hM₃ hD hrδ hε₁ hC_w.le
      hSf.le hB hB₁ hB₂ hC hB₀sf hB₀ hBβ hB'₀ hB'β hseries hPlain hL2 hHolder hMix hV
      (fun y hy x _ => hTransport y hy x),
    hProj, vector_physical_propagator_estimates hG U₀ V hG₀n hG₀ hGβ hBβn hG'₀ hG'β hVecP hVecL hVecH⟩

end CoreLean.WalkLocal
