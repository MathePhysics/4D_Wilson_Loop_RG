module

public import CoreLean.WalkVectorDirichletHolderValue
public import CoreLean.WalkUnitsHS

@[expose] public section

/-! The retained-domain geometry needed to compare transported gradient moduli. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SFBounds SmallFieldBlocks SmallFieldDecay SFBox SFBox.SeqDomBox Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Bnd" => Bond (SequenceAverages.N0 S)

/-- The twice-enlarged neighbourhood of a positive-scale block lies inside
a wide retained domain. Scale one uses the width of the Dirichlet domain.
At finer neighbourhoods of higher-scale centres, domain separation suffices. -/
theorem positive_scale_holder_sites_retained {D : Set Fine} (hW : WideDom S D)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (y : Bp S) (hPos : 1 ≤ S.toDomSeq.sc y.1) {z : Fine}
    (hz : Blocks.dinf z y.1 ≤ 2 * S.L ^ S.toDomSeq.sc y.1) : z ∈ D := by
  let j := S.toDomSeq.sc y.1
  have hy : y.1 ∈ S.toDomSeq.Ω j := (S.toDomSeq.mem_iff _ _).2 le_rfl
  by_cases h₁ : j = 1
  · have hy₁ : S.ef y.1 ∈ S.Ω 1 := S.mem_toDomSeq_Ω.mp (h₁ ▸ hy)
    have h : Blocks.dinf z y.1 ≤ 2 * S.L := by
      change Blocks.dinf z y.1 ≤ 2 * S.L ^ j at hz
      simpa only [h₁, pow_one] using hz
    exact hW z y.1 hy₁ (by omega)
  · have h₂ : 1 ≤ j - 1 := by
      change 1 ≤ j at hPos
      omega
    have he : (S.L : ℝ) ^ j = S.L * (S.L : ℝ) ^ (j - 1) := by
      rw [← pow_succ']
      congr 1
      have h : 0 < j := by change 1 ≤ j at hPos; omega
      omega
    have hz' : (Blocks.dinf z y.1 : ℝ) ≤ 2 * (S.L : ℝ) ^ j := by exact_mod_cast hz
    have ht : (Blocks.dinf z y.1 : ℝ) ≤ S.toDomSeq.RM * (S.L : ℝ) ^ (j - 1) := by
      rw [he, ← mul_assoc] at hz'
      exact hz'.trans (mul_le_mul_of_nonneg_right hRM (by positivity))
    have hΩ := mem_prev S.toDomSeq hy ht
    have hret : S.ef z ∈ S.Ω 1 := S.Ω_anti h₂ (S.mem_toDomSeq_Ω.mp hΩ)
    exact hW z z hret (by rw [dinf_self'' S]; omega)

/-- Both ends of every relevant path bond lie in the wide retained domain
at positive block scale. -/
theorem positive_scale_holder_path_retained {D : Set Fine} (hW : WideDom S D)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (y : Bp S) (hPos : 1 ≤ S.toDomSeq.sc y.1)
    (x : Fine) (γ : List Bnd) (hx : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1)
    (hpath : IsPath x γ) (hlen : γ.length ≤ S.L ^ S.toDomSeq.sc y.1) :
    ∀ b ∈ γ, b.site ∈ D ∧ b.plus ∈ D := by
  have hnear (z : Fine) (hz : Blocks.d1 x z ≤ γ.length) : Blocks.dinf z y.1 ≤ 2 * S.L ^ S.toDomSeq.sc y.1 := by
    have h₁ := Blocks.dinf_triangle z x y.1
    have h₂ : Blocks.dinf z x ≤ Blocks.d1 x z := by rw [Blocks.dinf_comm]; exact Blocks.dinf_le_d1 _ _
    omega
  intro b hb
  obtain ⟨h₀, h₁⟩ := path_ends hpath b hb
  exact ⟨positive_scale_holder_sites_retained hW hRM y hPos (hnear _ h₀),
    positive_scale_holder_sites_retained hW hRM y hPos (hnear _ h₁)⟩

/-- Transfer the transported signed-gradient difference on a positive-scale
block across a change of configuration outside the retained neighbourhood. -/
theorem signed_gradient_holder_frame_positive
    {D : Set Fine} (hW : WideDom S D)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {U V : Config N (SequenceAverages.N0 S)} (hUV : ∀ μ x, x ∈ nearD S D → U μ x = V μ x)
    (v : Forms) (hv : ∀ i x, x ∉ D → v i x = 0) (a : ℂ) (e : Bool) (ν i : Fin 4)
    (y : Bp S) (hPos : 1 ≤ S.toDomSeq.sc y.1) (x x' : Fine) (γ : List Bnd)
    (hx : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1)
    (hd : Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1) (hγ : IsShortest x x' γ) :
    Ad (U.hol γ) (vectorSignedDiff e a U ν v i x') - vectorSignedDiff e a U ν v i x =
      Ad (V.hol γ) (vectorSignedDiff e a V ν v i x') - vectorSignedDiff e a V ν v i x := by
  have hr := positive_scale_holder_path_retained hW hRM y hPos x γ hx hγ.1 (hγ.2.2.trans_le hd)
  have hHol : U.hol γ = V.hol γ := by
    unfold Config.hol
    congr 1
    refine List.map_congr_left fun b hb => ?_
    have hs := mem_nearD_of_mem (hr b hb).1
    have ht := mem_nearD_of_mem (hr b hb).2
    rcases b with ⟨t, k, sign⟩
    cases sign
    · change t - unit _ k ∈ nearD S D at ht
      simp only [Config.val, Bool.false_eq_true, ite_false, hUV k _ ht]
    · change t ∈ nearD S D at hs
      simp only [Config.val, ite_true, hUV k _ hs]
  simp only [hHol, vectorSignedDiff_apply, signedDiff_frame_eq e a ν hUV (v i) (hv i)]

/-- At scale zero every distinct pair entering the local Hölder bound is
a one-bond pair. The modulus follows from the neighbouring values. -/
theorem vector_holder_pair_scale_zero (U : Config N (SequenceAverages.N0 S)) (v : Forms)
    (y : Bp S) (hy : S.toDomSeq.sc y.1 = 0) {A M β : ℝ} (hA : 0 ≤ A)
    (hTrans : VectorBlockTransports S U y A)
    (hM : ∀ i z, Blocks.dinf z y.1 < 2 → ‖v i z‖ ≤ M)
    (i : Fin 4) (x x' : Fine) (γ : List Bnd)
    (hx : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1) (hne : x ≠ x')
    (hd : Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1) (hγ : IsShortest x x' γ) :
    ‖Ad (U.hol γ) (v i x') - v i x‖ ≤
      ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc y.1) ^ β * ((A + 1) * M) := by
  have hLen := hγ.2.2.trans_le hd
  have hx₀ : Blocks.dinf x y.1 < 1 := by simpa only [hy, pow_zero] using hx
  have hOne : Blocks.d1 x x' = 1 := by
    have hd₁ : Blocks.d1 x x' ≤ 1 := by simpa only [hy, pow_zero] using hd
    have hp := d1_pos hne
    omega
  have hx'₀ : Blocks.dinf x' y.1 < 2 := by
    have h₁ := Blocks.dinf_triangle x' x y.1
    have h₂ : Blocks.dinf x' x ≤ Blocks.d1 x x' := by
      rw [Blocks.dinf_comm]
      exact Blocks.dinf_le_d1 _ _
    omega
  have ht := hTrans x γ (Or.inl hx) hγ.1 hLen (v i x')
  rw [hOne, hy, Nat.cast_one, pow_zero, div_one, Real.one_rpow, one_mul]
  refine (norm_sub_le _ _).trans ?_
  exact (add_le_add (ht.trans (mul_le_mul_of_nonneg_left (hM i x' hx'₀) hA))
    (hM i x (by omega))).trans_eq (by ring)
-- Bound transport paths by their distance from the nonzero endpoint.
/-- Compare the local Hölder norm of a cutoff signed gradient with the norm
in the unitary gauge frame. The support of the cutoff and wide retained
domain give link agreement on every path in the comparison. -/
theorem signed_gradient_cutoff_holder_frame_positive
    {D : Set Fine} (hW : WideDom S D)
    (hRM : 3 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {X : Fin 4 → Fine → Mat} {α : ℝ} (hX : RegField S X α)
    (hα₀ : 0 ≤ α) (hα : 32 * S.L * α ≤ 1)
    (U : Config N (SequenceAverages.N0 S)) (u : Fine → Matˣ)
    (hu : ∀ x, (u x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hUV : ∀ μ x, x ∈ nearD S D → U μ x = ((cfgX X).gauge u) μ x)
    (v : Forms) (hv : ∀ i x, x ∉ D → v i x = 0) (a : ℂ) (e : Bool) (ν i : Fin 4)
    (y : Bp S) (hPos : 1 ≤ S.toDomSeq.sc y.1) {β F : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (ζ : Fine → ℝ)
    (hζ : ∀ x, S.L ^ S.toDomSeq.sc y.1 ≤ Blocks.dinf x y.1 → ζ x = 0)
    (hF : ∀ x, ‖(ζ x : ℂ) • vectorSignedDiff e a U ν v i x‖ ≤ F) :
    holderNorm S.L (S.toDomSeq.sc y.1) U β
      (fun (_ : Unit) x => (ζ x : ℂ) • vectorSignedDiff e a U ν v i x) ≤
    holderNorm S.L (S.toDomSeq.sc y.1)
      ((SmallPlaquettes.triv : Config N (SequenceAverages.N0 S)).gauge u) β
      (fun (_ : Unit) x => (ζ x : ℂ) • vectorSignedDiff e a ((cfgX X).gauge u) ν v i x) +
        12 * S.L * α * F := by
  let j := S.toDomSeq.sc y.1
  let V := (cfgX X).gauge u
  let f (x : Fine) := (ζ x : ℂ) • vectorSignedDiff e a U ν v i x
  have hRM' : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hL : (0 : ℝ) ≤ S.L := by positivity
    linarith only [hRM, hL]
  have hy : S.ef y.1 ∈ S.Ω j := S.mem_toDomSeq_Ω.mp ((S.toDomSeq.mem_iff _ _).2 le_rfl)
  have hPairs (x x' : Fine) (γ : List Bnd) (_hne : x ≠ x') (hd : Blocks.d1 x x' ≤ S.L ^ j)
      (hγ : IsShortest x x' γ) (hNZ : f x' ≠ 0) :
      (∀ b ∈ γ, U.val b = V.val b) ∧
        ∃ z, S.ef z ∈ S.Ω j ∧ Blocks.dinf x' z ≤ S.L ^ j := by
    have hx' : Blocks.dinf x' y.1 < S.L ^ j := by
      by_contra hn
      exact hNZ (by simp [f, hζ x' (le_of_not_gt hn)])
    refine ⟨?_, y.1, hy, hx'.le⟩
    intro b hb
    have hbtw := between_of_shortest hγ b hb
    have hNear (z : Fine) (h : Blocks.d1 x z + Blocks.d1 z x' = Blocks.d1 x x') : z ∈ nearD S D := by
      have hr : Blocks.dinf z y.1 ≤ 2 * S.L ^ j := by
        have h₁ := Blocks.dinf_triangle z x' y.1
        have h₂ := Blocks.dinf_le_d1 z x'
        omega
      exact mem_nearD_of_mem (positive_scale_holder_sites_retained hW hRM' y hPos hr)
    have hs := hNear b.site hbtw.1
    have ht := hNear b.plus hbtw.2
    rcases b with ⟨z, k, s⟩
    cases s
    · change z - unit _ k ∈ nearD S D at ht
      simp only [Config.val, Bool.false_eq_true, ite_false, hUV k _ ht, V]
    · change z ∈ nearD S D at hs
      simp only [Config.val, ite_true, hUV k _ hs, V]
  have key := holderNorm_cmp_end S hX hα₀ hα hRM (S.toDomSeq.sc_le y.1)
    U u hu hβ₀ hβ₁ f hF hPairs
  have hf : f = fun x => (ζ x : ℂ) • vectorSignedDiff e a V ν v i x := by
    funext x
    simp only [f, vectorSignedDiff_apply, V, signedDiff_frame_eq e a ν hUV (v i) (hv i)]
  change holderNorm S.L j U β (fun (_ : Unit) x => f x) ≤ _
  have hEq : (fun (_ : Unit) x => f x) = (fun (_ : Unit) x => (ζ x : ℂ) • vectorSignedDiff e a V ν v i x) := by
    funext k x
    exact congrFun hf x
  conv_rhs => rw [← hEq]
  exact key

end WalkLocal
end CoreLean

