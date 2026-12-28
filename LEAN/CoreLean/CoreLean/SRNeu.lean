module

public import CoreLean.NearDataY
public import CoreLean.OldTerms
public import CoreLean.SRFam
public import CoreLean.SRCore

@[expose] public section

/-! # `lem:square-root-walks`: the family of `(I + sΓ)^{-1}` on the functions on `S`

`neumann_family`: for a family `(Γ_ι)` of walk terms of data with `(θ, 0, δ)` whose terms read and write on `S`
(`R Γ_ι = Γ_ι = Γ_ιR`, `R` the restriction to `S`), and `s ∈ [0, 1/γ]` with `c₁(½, δ/2)N''θ/γ ≤ ½`: the union of the
family of the identity (`isWalkFamily_id`, the restriction `R`) and of the products `(-sΓ_{ι₁})⋯(-sΓ_{ιₙ})` along
linked sequences (`lem:walk-expansion-product`(ii) for the family `(-sΓ_ι)`, which has the constant `θ/γ` and the
numbers `b_ι/γ` for all these `s`) is a family with `(1 + 2θ/γ, 0, δ/2)`, with an index set, walks and numbers
independent of `s`, continuous in `s`, and an expansion of `R(I + sΓ)^{-1}R`, the inverse of `R + sΓ` on the range of
`R`, at the admissible quadruples on `T^{(0)}` at which `(Γ_ι)` is an expansion of `Γ`.
-/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}

local notation "E" => (LBond S → Mat)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

open Classical in
/-- The restriction to a set `S` of bonds. -/
def restrSet (Sset : Set (LBond S)) : E →L[ℂ] E :=
  ContinuousLinearMap.pi fun c => (if c ∈ Sset then (1 : ℂ) else 0) •
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond S => Mat) c

/-- **The inverse of `R + sΓ` on the range of `R`** (in an algebra): if `R² = R`, `RΓ = Γ = ΓR` and `Inv` is the
inverse of `1 + sΓ`, then `Inv' = R + (Inv - 1)` satisfies `Inv' = RInv'R` and `(R + sΓ)Inv' = R = Inv'(R + sΓ)`. -/
lemma restricted_inverse {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] (R Γ Inv : 𝒜) (s : ℂ) (hRR : R * R = R)
    (hRΓ : R * Γ = Γ) (hΓR : Γ * R = Γ) (h1 : (1 + s • Γ) * Inv = 1) (h2 : Inv * (1 + s • Γ) = 1) :
    R + (Inv - 1) = R * ((R + (Inv - 1)) * R) ∧ (R + s • Γ) * (R + (Inv - 1)) = R ∧
      (R + (Inv - 1)) * (R + s • Γ) = R := by
  set A := (1 : 𝒜) + s • Γ with hA
  have hRA : R * A = R + s • Γ := by rw [hA, mul_add, mul_one, mul_smul_comm, hRΓ]
  have hAR : A * R = R + s • Γ := by rw [hA, add_mul, one_mul, smul_mul_assoc, hΓR]
  have hcomm : R * A = A * R := hRA.trans hAR.symm
  have hIR : Inv * R = R * Inv := by
    calc Inv * R = Inv * R * (A * Inv) := by rw [h1, mul_one]
      _ = Inv * (R * A) * Inv := by noncomm_ring
      _ = Inv * (A * R) * Inv := by rw [hcomm]
      _ = (Inv * A) * (R * Inv) := by noncomm_ring
      _ = R * Inv := by rw [h2, one_mul]
  have hI1 : Inv - 1 = -s • (Inv * Γ) := by
    calc Inv - 1 = Inv - Inv * A := by rw [h2]
      _ = -s • (Inv * Γ) := by rw [hA, mul_add, mul_one, mul_smul_comm, neg_smul]; abel
  refine ⟨?_, ?_, ?_⟩
  · have e : R * ((Inv - 1) * R) = Inv - 1 := by
      rw [hI1, smul_mul_assoc, mul_smul_comm, mul_assoc, hΓR, ← mul_assoc, ← hIR, mul_assoc, hRΓ]
    rw [add_mul, mul_add, hRR, hRR, e]
  · rw [← hAR]
    calc A * R * (R + (Inv - 1)) = A * (R * R) + A * (R * Inv) - A * R := by noncomm_ring
      _ = A * R + A * (Inv * R) - A * R := by rw [hRR, hIR]
      _ = R := by rw [← mul_assoc, h1, one_mul]; abel
  · rw [← hRA]
    calc (R + (Inv - 1)) * (R * A) = (R * R) * A + (Inv * R) * A - R * A := by noncomm_ring
      _ = R * A + (R * Inv) * A - R * A := by rw [hRR, hIR]
      _ = R := by rw [mul_assoc, h2, mul_one]; abel

/-- **The family of `(R + sΓ)^{-1}` on the range of `R`**, `s ∈ [0, 1/γ]` (see the module documentation). -/
theorem neumann_family (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (hRM : S.L ≤ S.R * S.L ^ S.mM) {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {θ δ γ : ℝ}
    (hδ : 0 < δ) (hγ : 0 < γ) (hr : (S.toContSeq).r1 (1 / 2) (δ / 2) ≤ RM)
    (hsmall : (S.toContSeq).c1 (1 / 2) (δ / 2) * countN2 S.L RW * (1 / γ * θ) ≤ 1 / 2)
    {I : Type} {ω : I → RWalk hD RW} {b : I → ℝ} {Γf : I → Quad S N → E →L[ℂ] E}
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 θ 0 δ ω b Γf)
    {I₀ : Type} {ω₀ : I₀ → RWalk hD RW} {b₀ : I₀ → ℝ} {T₀ : I₀ → Quad S N → E →L[ℂ] E}
    (hT₀ : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 1 0 (δ / 2) ω₀ b₀ T₀) :
    let ω' := Sum.elim ω₀ (serW ω)
    let F := fun s : ℝ => Sum.elim T₀ (serK (ω := ω) (fun ι Φ => (-(s : ℂ)) • Γf ι Φ))
    ∃ b' : I₀ ⊕ SerIdx ω → ℝ,
      (∀ s ∈ Set.Icc (0 : ℝ) (1 / γ),
        IsWalkFamily G (dataKind S) (dataKind S) 𝔔 (1 + 2 * (1 / γ * θ)) 0 (δ / 2) ω' b' (F s)) ∧
      (∀ j Φ, ContinuousOn (fun s => F s j Φ) (Set.Icc 0 (1 / γ))) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) (1 / γ), ∀ Φ, Admissible hD RW 𝔔 Set.univ Φ →
        ∀ (R Γop : E →L[ℂ] E), R.comp R = R → R.comp Γop = Γop → Γop.comp R = Γop →
        IsWalkExpansion T₀ Φ R → IsWalkExpansion Γf Φ Γop →
        ∃ Inv : E →L[ℂ] E, Inv = R.comp (Inv.comp R) ∧ (R + (s : ℂ) • Γop).comp Inv = R ∧
          Inv.comp (R + (s : ℂ) • Γop) = R ∧ IsWalkExpansion (F s) Φ Inv := by
  intro ω' F
  have dk := dataKind_isBlockNorm (N := N) S hRM
  have dk0 : ∀ U (f : E) y, 0 ≤ (dataKind S).blk U f y := dk.nonneg
  obtain ⟨-, hwii⟩ := walk_expansion_product (hD := hD) (RW := RW) G h28 hsep
  -- the family `(-sΓ_ι)`, with the numbers `b_ι/γ`
  have hRs : ∀ s ∈ Set.Icc (0 : ℝ) (1 / γ), IsWalkFamily G (dataKind S) (dataKind S) 𝔔 (1 / γ * θ) 0 δ ω
      (fun ι => 1 / γ * b ι) (fun ι Φ => (-(s : ℂ)) • Γf ι Φ) := fun s hs =>
    hK.const_smul dk0 dk dataKind_act_smul _ (by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hs.1]; exact hs.2)
  have hs0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / γ) := ⟨le_rfl, by positivity⟩
  have step := fun s (hs : s ∈ Set.Icc (0 : ℝ) (1 / γ)) =>
    hwii (dataKind S) dk 𝔔 (1 / γ * θ) δ ω (fun ι => 1 / γ * b ι) (fun ι Φ => (-(s : ℂ)) • Γf ι Φ) (hRs s hs) hδ hr
      hsmall
  obtain ⟨ωP, hcP, -, -⟩ := step 0 hs0
  obtain rfl : ωP = serW ω := funext fun l => RWalk.ext_cubes (hcP l)
  let ωP := serW ω
  let LS := {l : List I // l ≠ [] ∧ l.IsChain fun ι ι' => (ω ι).Linked (ω ι')}
  let bP := fun (l : LS) =>
    (S.toContSeq).c1 (1 / 2) (δ / 2) ^ (l.1.length - 1) * (l.1.map fun ι => 1 / γ * b ι).prod
  let Px := fun (s : ℝ) (l : LS) (Φ : Quad S N) =>
    l.1.foldr (fun ι T => ((-(s : ℂ)) • Γf ι Φ).comp T) (ContinuousLinearMap.id ℂ E)
  have hP : ∀ s ∈ Set.Icc (0 : ℝ) (1 / γ),
      IsWalkFamily G (dataKind S) (dataKind S) 𝔔 (2 * (1 / γ * θ)) 0 (δ / 2) ωP bP (Px s) := by
    intro s hs
    obtain ⟨ω', hc', hf', -⟩ := step s hs
    have e : ω' = ωP := funext fun l => RWalk.ext_cubes ((hc' l).trans (hcP l).symm)
    subst e
    exact hf'
  refine ⟨Sum.elim b₀ bP, fun s hs => hT₀.sumElim (hP s hs),
    fun j Φ => ?_, ?_⟩
  · rcases j with j | l
    · exact continuousOn_const
    · exact continuousOn_foldr (fun ι s => (-(s : ℂ)) • Γf ι Φ)
        (fun ι => ((Complex.continuous_ofReal.neg).smul continuous_const).continuousOn) l.1
  · intro s hs Φ hΦ R Γop hRR hRΓ hΓR hTe hΓe
    have hRe : IsWalkExpansion (fun ι Φ => (-(s : ℂ)) • Γf ι Φ) Φ ((-(s : ℂ)) • Γop) := fun f => by
      simpa using (hΓe f).const_smul (-(s : ℂ))
    obtain ⟨-, -, -, hex⟩ := step s hs
    obtain ⟨Inv, h1, h2, hPe⟩ := hex Φ ((-(s : ℂ)) • Γop) hΦ hRe
    have h1' : (1 + (s : ℂ) • Γop) * Inv = 1 := by
      rw [show (1 : E →L[ℂ] E) + (s : ℂ) • Γop = ContinuousLinearMap.id ℂ E - (-(s : ℂ)) • Γop by
        rw [neg_smul, sub_neg_eq_add]; rfl]
      exact h1
    have h2' : Inv * (1 + (s : ℂ) • Γop) = 1 := by
      rw [show (1 : E →L[ℂ] E) + (s : ℂ) • Γop = ContinuousLinearMap.id ℂ E - (-(s : ℂ)) • Γop by
        rw [neg_smul, sub_neg_eq_add]; rfl]
      exact h2
    obtain ⟨e1, e2, e3⟩ := restricted_inverse R Γop Inv (s : ℂ) hRR hRΓ hΓR h1' h2'
    refine ⟨R + (Inv - 1), e1, e2, e3, ?_⟩
    have hU := IsWalkExpansion.sum hTe hPe
    have eq : R + (Inv - ContinuousLinearMap.id ℂ E) = R + (Inv - 1) := rfl
    rw [← eq]
    exact hU

end WalkFamilies
end CoreLean

end
