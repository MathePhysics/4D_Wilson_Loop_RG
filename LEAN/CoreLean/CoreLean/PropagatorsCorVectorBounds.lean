module

public import CoreLean.PropagatorsCorPhysicalBounds
public import CoreLean.WalkVectorDirichletLaplacianL2

@[expose] public section

/-! The vector propagator estimates on gradients and divergences of families. -/

namespace CoreLean.WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators
  Transports VecUnits
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "a₀" => SequenceAverages.a0 S
local notation "spacing[" y "]" => (a₀ * aB S y)
local notation "Green[" hG "," V "," ΩD "]" =>
  (GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' ΩD)
    (PairConcrete.aC_ne S))

/-- Contract the extra direction index with backward differences, or with
forward differences in the interchanged estimate. -/
noncomputable def physicalVectorDivergence (b : Bool) (a : ℂ)
    (V : Config N (SequenceAverages.N0 S)) (J : Fin 4 → Forms) : Forms :=
  a⁻¹ • vectorSignedDivergence b S V J

theorem physicalVectorDivergence_eq_sum (b : Bool) (a : ℂ)
    (V : Config N (SequenceAverages.N0 S)) (J : Fin 4 → Forms) :
    physicalVectorDivergence b a V J = ∑ ν, vectorSignedDiff b a V ν (J ν) := by
  funext i x
  simp only [physicalVectorDivergence, vectorSignedDiff_scale, Pi.smul_apply,
    vectorSignedDivergence, Finset.sum_apply, D1L_apply, Finset.smul_sum]

theorem physicalVectorDivergence_apply (b : Bool) (a : ℂ)
    (V : Config N (SequenceAverages.N0 S)) (J : Fin 4 → Forms) (i : Fin 4) (x : Fine) :
    physicalVectorDivergence b a V J i x = ∑ ν, signedDiff b a V ν (J ν i) x := by
  simp only [physicalVectorDivergence_eq_sum, Finset.sum_apply, vectorSignedDiff_apply]

theorem physicalVectorDivergence_backward (a : ℂ)
    (V : Config N (SequenceAverages.N0 S)) (J : Fin 4 → Forms) (i : Fin 4) :
    physicalVectorDivergence false a V J i = Ds1L a V (fun ν => J ν i) := by
  funext x
  rw [physicalVectorDivergence_apply]
  rfl

private theorem bc_eq_of_mem_propagator_block (y : Bp S) {x : Fine}
    (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1) :
    bc S.toDomSeq x = y.1 := by
  obtain ⟨z, _, hz⟩ := Finset.mem_image.mp y.2
  apply ((fiber_eq S.toDomSeq z x).2 ?_).trans hz
  rw [hz]
  exact (Finset.mem_filter.mp hx).2

/-- The pointwise value, output gradient, Laplacian and contracted source
gradient of the physical vector inverse. The mixed estimate allows both
interchanges independently. -/
theorem retained_vector_propagator_pointwise
    {G : GaugeGroup N} (hG : G.LieInput) {ΩD : Set (Tor (ellT S.L S.mT))}
    (U₀ V : Config N (SequenceAverages.N0 S)) {ε C C' r : ℝ}
    (hP : VectorWalkPointwiseClaims S hG ΩD U₀ V ε C C' r)
    (y p : Bp S) {x : Fine} (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1)
    (b d : Bool) (i κ : Fin 4) :
    let F := Green[hG,V,ΩD]
    let D₁ := vectorSignedDiff b (a₀ : ℂ) V κ
    let E := Real.exp (-(r * dB S y p))
    (∀ (J : Forms) (m : ℝ), 0 ≤ m → (∀ j z, ‖J j z‖ ≤ m) →
      SuppIn (↑(Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1) : Set Fine) J →
      ‖F J i x‖ ≤ C * spacing[y] ^ 2 * E * m ∧
      ‖D₁ (F J) i x‖ ≤ C * spacing[y] * E * m ∧
      ‖Lap (a₀ : ℂ) V (F J i) x‖ ≤ C * E * m) ∧
    ∀ (J : Fin 4 → Forms) (m : ℝ), 0 ≤ m → (∀ ν j z, ‖J ν j z‖ ≤ m) →
      let K := physicalVectorDivergence d (a₀ : ℂ) V J
      ((∀ ν, SuppIn (↑(Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1) : Set Fine) (J ν)) →
        ‖F K i x‖ ≤ 4 * (C * spacing[y] * E * m)) ∧
      ((∀ ν j z, aB S p ≤ (Blocks.dinf z p.1 : ℝ) → J ν j z = 0) →
        ∀ B : ℝ, 0 ≤ B →
          (∀ ν j, holderNorm S.L (S.toDomSeq.sc p.1) U₀ ε (fun (_ : Unit) z => J ν j z) ≤ B) →
          ‖D₁ (F K) i x‖ ≤ 4 * (C' * E * (B + m))) := by
  intro F D₁ E
  have hbc := bc_eq_of_mem_propagator_block y hx
  have hsp : vectorBlockSpacing S x = spacing[y] := by
    dsimp only [vectorBlockSpacing, aB]
    rw [← sc_bc S.toDomSeq x, hbc]
  have hE : Real.exp (-(r * S.dF (bc S.toDomSeq x) p.1)) = E := by
    dsimp only [E, dB]
    rw [hbc]
  have hSupport (J : Forms) (hJ :
      SuppIn (↑(Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1) : Set Fine) J) :
      ∀ j z, bc S.toDomSeq z ≠ p.1 → J j z = 0 :=
    fun j z hz => hJ j z (fun hz' => hz (bc_eq_of_mem_propagator_block p hz'))
  refine ⟨?_, ?_⟩
  · intro J m hm hJ hs
    obtain ⟨h₀, h₁, _, hΔ⟩ := (hP p J m hm hJ b d i κ 0 x).1 (hSupport J hs)
    rw [hE, hsp] at h₀ h₁
    rw [hE] at hΔ
    exact ⟨h₀, h₁, hΔ⟩
  · intro J m hm hJ K
    constructor
    · intro hs
      dsimp only [K]
      simp only [physicalVectorDivergence_eq_sum, map_sum, Finset.sum_apply]
      refine norm_four_sum_le _ fun ν => ?_
      have hν := ((hP p (J ν) m hm (hJ ν) b d i κ ν x).1 (hSupport _ (hs ν))).2.2.1
      rw [hE, hsp] at hν
      exact hν
    · intro hs B hB hJB
      dsimp only [K]
      simp only [physicalVectorDivergence_eq_sum, map_sum, Finset.sum_apply]
      refine norm_four_sum_le _ fun ν => ?_
      have hν := (hP p (J ν) m hm (hJ ν) b d i κ ν x).2 (hs ν) B hB (hJB ν)
      rw [hE] at hν
      exact hν

/-- The physical vector cutoff Hölder estimates with either output sign
and either sign in the contracted source. -/
theorem retained_vector_propagator_cutoff_holder
    {G : GaugeGroup N} (hG : G.LieInput) {ΩD : Set (Tor (ellT S.L S.mT))}
    (U₀ V : Config N (SequenceAverages.N0 S)) {β₀ ε C C' r : ℝ}
    (hH : VectorWalkFullHolderClaims S hG ΩD U₀ V β₀ ε C C' r)
    (y p : Bp S) (β : ℝ) (hβ : 0 ≤ β) (hβ₀ : β ≤ β₀)
    (ζ : Fine → ℝ) {Z₀ Zβ : ℝ} (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ)
    (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ) (b d : Bool) (i κ : Fin 4) :
    let F := Green[hG,V,ΩD]
    let D₁ := vectorSignedDiff b (a₀ : ℂ) V κ
    let E := (Z₀ + Zβ) * Real.exp (-(r * dB S y p))
    let cut (g : Forms) := fun x => (ζ x : ℂ) • g i x
    (∀ (J : Forms) (m : ℝ), 0 ≤ m → (∀ j z, ‖J j z‖ ≤ m) →
      (∀ j z, aB S p ≤ (Blocks.dinf z p.1 : ℝ) → J j z = 0) →
      ScalarCutoffHolderBound U₀ V y β (cut (D₁ (F J))) (C * spacing[y] * E * m)) ∧
    ∀ (J : Fin 4 → Forms) (m : ℝ), 0 ≤ m → (∀ ν j z, ‖J ν j z‖ ≤ m) →
      (∀ ν j z, aB S p ≤ (Blocks.dinf z p.1 : ℝ) → J ν j z = 0) →
      let K := physicalVectorDivergence d (a₀ : ℂ) V J
      ScalarCutoffHolderBound U₀ V y β (cut (F K)) (4 * (C * spacing[y] * E * m)) ∧
      (β + ε ≤ 1 → ∀ B : ℝ, 0 ≤ B →
        (∀ ν j, holderNorm S.L (S.toDomSeq.sc p.1) U₀ (β + ε) (fun (_ : Unit) z => J ν j z) ≤ B) →
        ScalarCutoffHolderBound U₀ V y β (cut (D₁ (F K))) (4 * (C' * E * (B + m)))) := by
  intro F D₁ E cut
  refine ⟨?_, ?_⟩
  · intro J m hm hJ hs
    exact (hH β hβ hβ₀ y p b d i κ 0 J m hm hJ hs ζ Z₀ Zβ hZ₀ hZβ hζ).1
  · intro J m hm hJ hs K
    let Jd (ν : Fin 4) := vectorSignedDiff d (a₀ : ℂ) V ν (J ν)
    have hK : K = ∑ ν, Jd ν := physicalVectorDivergence_eq_sum d _ V J
    have hν (ν : Fin 4) := hH β hβ hβ₀ y p b d i κ ν
      (J ν) m hm (hJ ν) (hs ν) ζ Z₀ Zβ hZ₀ hZβ hζ
    constructor
    · have he : cut (F K) = fun x => ∑ ν, cut (F (Jd ν)) x := by
        funext x
        simp only [cut, hK, map_sum, Finset.sum_apply, Finset.smul_sum]
      rw [he]
      exact cutoff_holder_four_sum U₀ V y _ (fun ν => (hν ν).2.1)
    · intro hβε B hB hJB
      have he : cut (D₁ (F K)) = fun x => ∑ ν, cut (D₁ (F (Jd ν))) x := by
        funext x
        simp only [cut, hK, map_sum, Finset.sum_apply, Finset.smul_sum]
      rw [he]
      exact cutoff_holder_four_sum U₀ V y _ (fun ν => (hν ν).2.2 hβε B hB (hJB ν))

/-- The fine-lattice Hilbert–Schmidt norm with the site volume `a₀⁴`. -/
noncomputable def physicalVectorL2 (J : Forms) : ℝ := a₀ ^ 2 * n2 J

/-- A family is measured by the square sum of its constituent form norms. -/
noncomputable def physicalVectorFamilyL2 {ι : Type*} [Fintype ι] (J : ι → Forms) : ℝ :=
  Real.sqrt (∑ ν, physicalVectorL2 (J ν) ^ 2)

omit [NeZero N] in
theorem physicalVectorL2_nonneg (J : Forms) : 0 ≤ physicalVectorL2 J :=
  mul_nonneg (sq_nonneg _) (n2_nonneg J)

omit [NeZero N] in
private theorem physicalVectorFamilyL2_le_of
    {ι : Type*} [Fintype ι] (J : ι → Forms) {H : ℝ} (hH : 0 ≤ H)
    (h : ∀ ν, physicalVectorL2 (J ν) ≤ H) :
    physicalVectorFamilyL2 J ≤ Real.sqrt (Fintype.card ι : ℝ) * H :=
  sqrt_sum_sq_le _ hH fun ν => ⟨physicalVectorL2_nonneg _, h ν⟩

omit [NeZero N] in
private theorem physicalVectorL2_cutoff_le
    (Y : Finset Fine) (ζ : Fine → ℝ) {Z : ℝ} (hZ : 0 ≤ Z)
    (hζ : ∀ x, x ∉ Y → ζ x = 0) (hζZ : ∀ x ∈ Y, |ζ x| ≤ Z) (J : Forms) :
    physicalVectorL2 (HL ζ J) ≤ a₀ ^ 2 * (Z * n2 (restr (↑Y : Set Fine) J)) := by
  have he : HL ζ J = restr (↑Y : Set Fine) (fun i x => (ζ x : ℂ) • J i x) := by
    funext i x
    by_cases hx : x ∈ Y
    · simp [HL_apply, hmul, restr, hx]
    · simp [HL_apply, hmul, restr, hx, hζ x hx]
  rw [he]
  exact mul_le_mul_of_nonneg_left (n2_restr_site_smul Y (fun x => (ζ x : ℂ)) J hZ
    (fun x hx => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hζZ x hx)) (sq_nonneg _)

/-- The value and the full first and second output gradients in physical
block `L²`, with a cutoff and either sign at each difference. -/
theorem retained_vector_propagator_output_L2
    {G : GaugeGroup N} (hG : G.LieInput) {ΩD : Set (Tor (ellT S.L S.mT))}
    (V : Config N (SequenceAverages.N0 S)) {C r : ℝ} (hC : 0 ≤ C)
    (hL2 : VectorWalkL2Claims S hG ΩD V C r)
    (y p : Bp S) (ζ : Fine → ℝ) {Z : ℝ} (hZ : 0 ≤ Z)
    (hζ : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 → ζ x = 0)
    (hζZ : ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1, |ζ x| ≤ Z)
    (J : Forms) (hJ : SuppIn (↑(Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1) : Set Fine) J)
    (b d : Bool) :
    let F := Green[hG,V,ΩD]
    let D (s : Bool) := vectorSignedDiff s (a₀ : ℂ) V
    let E := Z * (C * Real.exp (-(r * dB S y p))) * physicalVectorL2 J
    physicalVectorL2 (HL ζ (F J)) ≤ spacing[y] ^ 2 * E ∧
    physicalVectorFamilyL2 (fun κ => HL ζ (D b κ (F J))) ≤ 2 * (spacing[y] * E) ∧
    physicalVectorFamilyL2 (fun q : Fin 4 × Fin 4 => HL ζ (D b q.1 (D d q.2 (F J)))) ≤ 4 * E := by
  intro F D E
  let Y := Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1
  have hs : 0 ≤ spacing[y] := mul_nonneg (SequenceAverages.a0_pos S).le (aB_pos S y).le
  have hE : 0 ≤ E := by
    dsimp only [E]
    exact mul_nonneg (mul_nonneg hZ (mul_nonneg hC (Real.exp_pos _).le)) (physicalVectorL2_nonneg _)
  have hcut (v : Forms) (s : ℝ)
      (hv : n2 (restr (↑Y : Set Fine) v) ≤ s * (C * Real.exp (-(r * dB S y p)) * n2 J)) :
      physicalVectorL2 (HL ζ v) ≤ s * E := by
    refine (physicalVectorL2_cutoff_le Y ζ hZ hζ hζZ v).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hZ) (sq_nonneg _)).trans_eq ?_)
    dsimp only [E, physicalVectorL2]
    ring
  refine ⟨hcut _ _ (hL2 y p J hJ b d 0 0).1, ?_, ?_⟩
  · have h := physicalVectorFamilyL2_le_of (fun κ => HL ζ (D b κ (F J))) (mul_nonneg hs hE)
      (fun κ => hcut _ _ (hL2 y p J hJ b d κ 0).2.1)
    simpa only [sqrt_card_fin4] using h
  · have h := physicalVectorFamilyL2_le_of
      (fun q : Fin 4 × Fin 4 => HL ζ (D b q.1 (D d q.2 (F J)))) hE
      (fun q => by
        have hq := hL2 y p J hJ b d q.1 q.2
        have hq' := hcut (D b q.1 (D d q.2 (F J))) 1 (by
          rw [one_mul]
          exact hq.2.2.2.1)
        simpa only [one_mul] using hq')
    simpa only [sqrt_card_fin4_prod] using h

omit [NeZero N] in
theorem physicalVectorL2_le_family {ι : Type*} [Fintype ι] (J : ι → Forms) (i : ι) :
    physicalVectorL2 (J i) ≤ physicalVectorFamilyL2 J :=
  le_sqrt_sum_sq (fun κ => physicalVectorL2 (J κ)) i (physicalVectorL2_nonneg _)

omit [NeZero N] in
private theorem physicalVectorL2_four_sum_le (J : Fin 4 → Forms) {H : ℝ}
    (h : ∀ ν, physicalVectorL2 (J ν) ≤ H) : physicalVectorL2 (∑ ν, J ν) ≤ 4 * H := by
  have hzero : physicalVectorL2 (0 : Forms) ≤ 0 := by simp [physicalVectorL2, n2_zero]
  have hadd (v w : Forms) : physicalVectorL2 (v + w) ≤
      physicalVectorL2 v + physicalVectorL2 w := by
    dsimp only [physicalVectorL2]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (n2_add _ _) (sq_nonneg _)
  refine (Finset.le_sum_of_subadditive physicalVectorL2 hzero hadd Finset.univ J).trans ?_
  exact (Finset.sum_le_sum fun ν _ => h ν).trans_eq (by simp)

/-- The physical block `L²` bounds with a contracted source gradient,
with both a source and an output gradient, and with two source gradients. -/
theorem retained_vector_propagator_source_L2
    {G : GaugeGroup N} (hG : G.LieInput) {ΩD : Set (Tor (ellT S.L S.mT))}
    (V : Config N (SequenceAverages.N0 S)) {C r : ℝ} (hC : 0 ≤ C)
    (hL2 : VectorWalkL2Claims S hG ΩD V C r)
    (y p : Bp S) (ζ : Fine → ℝ) {Z : ℝ} (hZ : 0 ≤ Z)
    (hζ : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 → ζ x = 0)
    (hζZ : ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1, |ζ x| ≤ Z) (b d : Bool) :
    let F := Green[hG,V,ΩD]
    let D₁ := vectorSignedDiff b (a₀ : ℂ) V
    let div (s : Bool) := physicalVectorDivergence s (a₀ : ℂ) V
    let E := Z * (C * Real.exp (-(r * dB S y p)))
    let Supp := SuppIn (N := N) (↑(Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1) : Set Fine)
    (∀ (J : Fin 4 → Forms), (∀ ν, Supp (J ν)) →
      physicalVectorL2 (HL ζ (F (div d J))) ≤
        4 * (spacing[y] * E * physicalVectorFamilyL2 J) ∧
      physicalVectorFamilyL2 (fun κ => HL ζ (D₁ κ (F (div d J)))) ≤
        8 * (E * physicalVectorFamilyL2 J)) ∧
    ∀ (J : Fin 4 → Fin 4 → Forms), (∀ κ ν, Supp (J κ ν)) →
      physicalVectorL2 (HL ζ (F (div b (fun κ => div d (J κ))))) ≤
        16 * (E * physicalVectorFamilyL2 (fun q : Fin 4 × Fin 4 => J q.1 q.2)) := by
  intro F D₁ div E Supp
  let D₂ := vectorSignedDiff d (a₀ : ℂ) V
  let Y := Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1
  have hs : 0 ≤ spacing[y] := mul_nonneg (SequenceAverages.a0_pos S).le (aB_pos S y).le
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hcut (v J : Forms) (s : ℝ)
      (hv : n2 (restr (↑Y : Set Fine) v) ≤ s * (C * Real.exp (-(r * dB S y p)) * n2 J)) :
      physicalVectorL2 (HL ζ v) ≤ s * E * physicalVectorL2 J := by
    refine (physicalVectorL2_cutoff_le Y ζ hZ hζ hζZ v).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hZ) (sq_nonneg _)).trans_eq ?_)
    dsimp only [E, physicalVectorL2]
    ring
  constructor
  · intro J hJ
    constructor
    · dsimp only [div]
      simp only [physicalVectorDivergence_eq_sum, map_sum]
      refine physicalVectorL2_four_sum_le _ fun ν => ?_
      exact (hcut _ _ _ (hL2 y p (J ν) (hJ ν) b d 0 ν).2.2.1).trans
        (mul_le_mul_of_nonneg_left (physicalVectorL2_le_family J ν) (mul_nonneg hs hE))
    · have hκ (κ : Fin 4) : physicalVectorL2 (HL ζ (D₁ κ (F (div d J)))) ≤
          4 * (E * physicalVectorFamilyL2 J) := by
        dsimp only [div]
        simp only [physicalVectorDivergence_eq_sum, map_sum]
        refine physicalVectorL2_four_sum_le _ fun ν => ?_
        have hν := hcut (D₁ κ (F (D₂ ν (J ν)))) (J ν) 1 (by
          rw [one_mul]
          exact (hL2 y p (J ν) (hJ ν) b d κ ν).2.2.2.2.1)
        rw [one_mul] at hν
        exact hν.trans (mul_le_mul_of_nonneg_left (physicalVectorL2_le_family J ν) hE)
      have h := physicalVectorFamilyL2_le_of _
        (mul_nonneg (by norm_num) (mul_nonneg hE (Real.sqrt_nonneg _))) hκ
      rw [sqrt_card_fin4] at h
      exact h.trans_eq (by dsimp only [physicalVectorFamilyL2]; ring)
  · intro J hJ
    let K (q : Fin 4 × Fin 4) := J q.1 q.2
    dsimp only [div]
    simp only [physicalVectorDivergence_eq_sum, map_sum]
    have h := physicalVectorL2_four_sum_le
      (fun κ => ∑ ν, HL ζ (F (D₁ κ (D₂ ν (J κ ν))))) (H := 4 * (E * physicalVectorFamilyL2 K))
      (fun κ => physicalVectorL2_four_sum_le _ fun ν => by
        have hν := hcut (F (D₁ κ (D₂ ν (J κ ν)))) (J κ ν) 1 (by
          rw [one_mul]
          exact (hL2 y p (J κ ν) (hJ κ ν) b d κ ν).2.2.2.2.2)
        rw [one_mul] at hν
        exact hν.trans (mul_le_mul_of_nonneg_left (physicalVectorL2_le_family K (κ, ν)) hE))
    exact h.trans_eq (by dsimp only [K]; ring)

end CoreLean.WalkLocal
