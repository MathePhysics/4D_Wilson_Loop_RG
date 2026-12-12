import CoreLean.VW4e2

/-! # `lem:vertex-walks`(ii): terms independent of the second entry; terms with the same index

BALABAN_CORE.tex, proof of `lem:vertex-walks`(ii) (l. 10215): "the terms `λ_ι`, `G'^T_ω`, and `P_π` do not depend
on the second entry", and "the sums of the terms with the same index form a family with the sums of the numbers and of
the constants". For a family whose domains are closed under `Φ ↦ Φ₀ = (𝐔, 0, 0, 0)` (`QvT_reset`), the terms
`K_ι(Φ₀)` form a family with the same walks, numbers and constants, are expansions where the old ones are at `Φ₀`, and
depend on `Φ` through `𝐔` only (`IsWalkFamily.reset`). Two families with the same index set and walks, whose block
norm is subadditive on the sums of their outputs and whose gauge action is additive, sum termwise to a family with
the sums of the numbers and of the constants (`IsWalkFamily.add_same`). A family whose walks have the cubes of
other walks is a family with these walks (`IsWalkFamily.congr_walks`).
* `Quad.reset`, `IsWalkFamily.reset`, `IsWalkExpansion.reset`, `QvT_reset`, `IsWalkFamily.add_same`,
  `RWalk.ext_cubes`, `IsWalkFamily.congr_walks`. -/

open scoped Matrix.Norms.L2Operator
open Complex

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))} {RW : ℕ} {G : GaugeGroup N}
  {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
  {κ₁ : ObjKind (N := N) (S := S) E₁} {κ₂ : ObjKind (N := N) (S := S) E₂}

/-- The quadruple `(𝐔, 0, 0, 0)`. -/
def Quad.reset (Φ : Quad S N) : Quad S N := ⟨Φ.U, 0, 0, 0⟩

lemma Quad.reset_gauge (Φ : Quad S N) (u : Fine → GLN) : (Φ.gauge u).reset = Φ.reset.gauge u := by
  simp only [Quad.reset, Quad.gauge]
  congr 1
  · funext μ ν x
    simp [Ad]
  · funext x
    simp [Ad]
  · funext μ x
    simp [RelativeAverage.AdF, Ad]

lemma Quad.reset_move (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) :
    (Quad.move U v).reset = Quad.move U (v.1, 0, 0, 0) := rfl

/-- **The terms at `(𝐔, 0, 0, 0)`** form a family with the same walks, numbers, and constants. -/
theorem IsWalkFamily.reset {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type*} {ω : I → RWalk hD RW} {b : I → ℝ}
    {K : I → Quad S N → E₁ →L[ℂ] E₂} (h : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K)
    (h𝔔 : ∀ q r Φ, Φ ∈ 𝔔 q r → Φ.reset ∈ 𝔔 q r) (h0 : (0 : Mat) ∈ G.lieC) :
    IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b (fun ι Φ => K ι Φ.reset) := by
  have hadm : ∀ {X} {Φ : Quad S N}, Admissible hD RW 𝔔 X Φ → Admissible hD RW 𝔔 X Φ.reset :=
    fun hΦ q r hq hr hX => h𝔔 q r _ (hΦ q r hq hr hX)
  refine ⟨h.b_nonneg, fun ι Φ hΦ f => h.reads_last ι Φ.reset (hadm hΦ) f,
    fun ι Φ hΦ f y hy => h.vanishes_first ι Φ.reset (hadm hΦ) f y hy,
    fun ι Φ hΦ f y hy => h.bound ι Φ.reset (hadm hΦ) f y hy, fun ι Φ Φ' hEq => ?_, ?_, ?_, h.majorant⟩
  · refine h.local_quad ι _ _ ⟨fun x _ => rfl, fun μ x hx hx' => ⟨(hEq.2.1 μ x hx hx').1, rfl⟩,
      fun μ ν x _ _ _ _ => rfl⟩
  · intro ι U v W _ _ φ hv hΦ
    let φ' : W →L[ℂ] (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
        Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) :=
      (ContinuousLinearMap.inl ℂ _ _).comp ((ContinuousLinearMap.fst ℂ _ _).comp φ)
    have heq : ∀ w, (Quad.move U (v + φ w)).reset = Quad.move U ((v.1, 0, 0, 0) + φ' w) := by
      intro w
      rw [Quad.reset_move]
      congr 1
      simp [φ']
    have hv' : ∀ w, LieCQuad G ((v.1, 0, 0, 0) + φ' w) := by
      intro w
      refine ⟨fun μ x => ?_, fun μ ν x => ?_, fun x => ?_, fun μ x => ?_⟩
      · simpa [φ'] using (hv w).1 μ x
      · simpa [φ'] using h0
      · simpa [φ'] using h0
      · simpa [φ'] using h0
    have hΦ' : Admissible hD RW 𝔔 (ω ι).X (Quad.move U (v.1, 0, 0, 0)) := by
      rw [← Quad.reset_move]
      exact hadm hΦ
    have := h.holo ι U (v.1, 0, 0, 0) φ' hv' hΦ'
    simp only [heq]
    exact this
  · intro ι Φ u hu hΦ hΦu f
    rw [Quad.reset_gauge]
    exact h.covariant ι Φ.reset u hu (hadm hΦ) (by rw [← Quad.reset_gauge]; exact hadm hΦu) f

lemma IsWalkExpansion.reset {I : Type*} {K : I → Quad S N → E₁ →L[ℂ] E₂} {Φ : Quad S N} {A : E₁ →L[ℂ] E₂}
    (h : IsWalkExpansion K Φ.reset A) : IsWalkExpansion (fun ι Φ => K ι Φ.reset) Φ A := h

/-- **`𝔔^γ_v` is closed under the reset.** -/
lemma QvT_reset (c γ β : ℝ) (hγ : 0 < γ) (q : Cube S hM hR) (r : ℕ) (Φ : Quad S N)
    (hΦ : Φ ∈ QvT (hM := hM) (hR := hR) (N := N) G c γ β q r) : Φ.reset ∈ QvT (hM := hM) (hR := hR) (N := N) G c γ β q r := by
  unfold QvT at hΦ ⊢
  split_ifs at hΦ ⊢ with hr
  · refine ⟨hΦ.1, lt_of_le_of_lt ?_ hγ⟩
    have hs : ∀ {ι : Type} (P : ι → Fine → Prop),
        supIn (fun (_ : ι) (_ : Fine) => (0 : Mat)) P ≤ 0 := by
      intro ι P
      refine Real.sSup_nonpos ?_
      rintro t ⟨a, _, rfl⟩
      simp
    have hh : ∀ {ι : Type} (j : ℕ) (U : Config N (SequenceAverages.N0 S)) (P : ι → Fine → Prop) (X : Set Fine),
        holdIn j U β (fun (_ : ι) (_ : Fine) => (0 : Mat)) P X ≤ 0 := by
      intro ι j U P X
      refine Real.sSup_nonpos ?_
      rintro t ⟨a, _, rfl⟩
      simp [holdTerm, Ad]
    have hsp := (Lattices.sp_pos (k := S.k) S.Lpos q.1).le
    have h1 := hs (ι := Fin 4 × Fin 4) (plaqIn (enl q 9))
    have h2 := hh (ι := Fin 4 × Fin 4) q.1 Φ.U (plaqIn (enl q 9)) (enl q 9)
    have h3 := hs (ι := Unit) (siteIn (enl q 9))
    have h4 := hh (ι := Unit) q.1 Φ.U (siteIn (enl q 9)) (enl q 9)
    have h5 := hs (ι := Fin 4) (bondIn (enl q 9))
    unfold vxSize
    simp only [Quad.reset]
    have e1 : (fun i : Fin 4 × Fin 4 => (0 : Form2 N (SequenceAverages.N0 S)) i.1 i.2) =
        fun (_ : Fin 4 × Fin 4) (_ : Fine) => (0 : Mat) := rfl
    have e2 : (fun _ : Unit => (0 : Form0 N (SequenceAverages.N0 S))) = fun (_ : Unit) (_ : Fine) => (0 : Mat) := rfl
    have e3 : (0 : Form1 N (SequenceAverages.N0 S)) = fun (_ : Fin 4) (_ : Fine) => (0 : Mat) := rfl
    rw [e1, e2, e3]
    have k1 : sp S.L S.k q.1 ^ 2 * (supIn (fun (_ : Fin 4 × Fin 4) (_ : Fine) => (0 : Mat)) (plaqIn (enl q 9)) +
        holdIn q.1 Φ.U β (fun (_ : Fin 4 × Fin 4) (_ : Fine) => (0 : Mat)) (plaqIn (enl q 9)) (enl q 9)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have k2 : sp S.L S.k q.1 ^ 2 * (supIn (fun (_ : Unit) (_ : Fine) => (0 : Mat)) (siteIn (enl q 9)) +
        holdIn q.1 Φ.U β (fun (_ : Unit) (_ : Fine) => (0 : Mat)) (siteIn (enl q 9)) (enl q 9)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have k3 : sp S.L S.k q.1 ^ 3 * supIn (fun (_ : Fin 4) (_ : Fine) => (0 : Mat)) (bondIn (enl q 9)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) h5
    linarith
  · trivial

/-- **The sums of the terms with the same index** form a family with the sums of the numbers and of the constants. -/
theorem IsWalkFamily.add_same {B₁ B₂ : ℝ} {p : ℤ} {δ : ℝ} {I : Type*} {ω : I → RWalk hD RW} {b₁ b₂ : I → ℝ}
    {K₁ K₂ : I → Quad S N → E₁ →L[ℂ] E₂} (h₁ : IsWalkFamily G κ₁ κ₂ 𝔔 B₁ p δ ω b₁ K₁)
    (h₂ : IsWalkFamily G κ₁ κ₂ 𝔔 B₂ p δ ω b₂ K₂) (hnn : ∀ U g y, 0 ≤ κ₂.blk U g y)
    (hsub : ∀ ι Φ, Admissible hD RW 𝔔 (ω ι).X Φ → ∀ f y,
      κ₂.blk Φ.U (K₁ ι Φ f + K₂ ι Φ f) y ≤ κ₂.blk Φ.U (K₁ ι Φ f) y + κ₂.blk Φ.U (K₂ ι Φ f) y)
    (hact : ∀ u g g', κ₂.act u (g + g') = κ₂.act u g + κ₂.act u g') :
    IsWalkFamily G κ₁ κ₂ 𝔔 (B₁ + B₂) p δ ω (fun ι => b₁ ι + b₂ ι) (fun ι Φ => K₁ ι Φ + K₂ ι Φ) := by
  refine ⟨fun ι => add_nonneg (h₁.b_nonneg ι) (h₂.b_nonneg ι), fun ι Φ hΦ f => ?_, fun ι Φ hΦ f y hy => ?_,
    fun ι Φ hΦ f y hy => ?_, fun ι Φ Φ' hEq => ?_, fun ι U v W _ _ φ hv hΦ => ?_,
    fun ι Φ u hu hΦ hΦu f => ?_, fun q r s hs => ?_⟩
  · simp only [ContinuousLinearMap.add_apply]
    rw [← h₁.reads_last ι Φ hΦ f, ← h₂.reads_last ι Φ hΦ f]
  · refine le_antisymm ?_ (hnn _ _ _)
    have := hsub ι Φ hΦ f y
    rw [h₁.vanishes_first ι Φ hΦ f y hy, h₂.vanishes_first ι Φ hΦ f y hy] at this
    simpa using this
  · refine (hsub ι Φ hΦ f y).trans ?_
    refine (add_le_add (h₁.bound ι Φ hΦ f y hy) (h₂.bound ι Φ hΦ f y hy)).trans_eq ?_
    ring
  · simp only [h₁.local_quad ι Φ Φ' hEq, h₂.local_quad ι Φ Φ' hEq]
  · exact (h₁.holo ι U v φ hv hΦ).add (h₂.holo ι U v φ hv hΦ)
  · simp only [ContinuousLinearMap.add_apply]
    rw [h₁.covariant ι Φ u hu hΦ hΦu f, h₂.covariant ι Φ u hu hΦ hΦu f, hact]
  · rw [Finset.sum_add_distrib]
    exact add_le_add (h₁.majorant q r s hs) (h₂.majorant q r s hs)

lemma IsWalkExpansion.add_same {I : Type*} {K₁ K₂ : I → Quad S N → E₁ →L[ℂ] E₂} {Φ : Quad S N}
    {A₁ A₂ : E₁ →L[ℂ] E₂} (h₁ : IsWalkExpansion K₁ Φ A₁) (h₂ : IsWalkExpansion K₂ Φ A₂) :
    IsWalkExpansion (fun ι Φ => K₁ ι Φ + K₂ ι Φ) Φ (A₁ + A₂) := fun f => by
  simpa using (h₁ f).add (h₂ f)

lemma RWalk.ext_cubes {ω ω' : RWalk hD RW} (h : ω.cubes = ω'.cubes) : ω = ω' := by
  cases ω
  cases ω'
  simp only at h
  subst h
  rfl

/-- **Equal walks**: a family whose walks have the cubes of the walks `ω'` is a family with the walks `ω'`. -/
theorem IsWalkFamily.congr_walks {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type*} {ω ω' : I → RWalk hD RW} {b : I → ℝ}
    {K : I → Quad S N → E₁ →L[ℂ] E₂} (h : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K)
    (hω : ∀ ι, (ω ι).cubes = (ω' ι).cubes) : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω' b K := by
  have : ω = ω' := funext fun ι => RWalk.ext_cubes (hω ι)
  subst this
  exact h

end WalkFamilies
end CoreLean

end
