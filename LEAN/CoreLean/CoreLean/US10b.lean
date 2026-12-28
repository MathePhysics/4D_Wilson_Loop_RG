module

public import CoreLean.PresLieBase
public import CoreLean.FamE
public import CoreLean.US10a

@[expose] public section

/-! # `lem:unit-second-entry`, US10b: the family of `(x + Γ_S(𝐔, 𝐉))^{-1}`, uniformly in `x`

BALABAN_CORE.tex, proof of `lem:unit-second-entry`, (iii): "By (ii) and Lemma `walk-expansion-product`(i), with
`p' = 0`, the family `(𝒲_κ)` has the exponent `0` and a constant `θ_𝒲 := CγC^U_inv`; for `γ` small, part (ii) of that
lemma gives the family of the products `𝒲_{κ_1}⋯𝒲_{κ_m}` with the constant `2θ_𝒲`, and part (i) their products with
the family of `(x + Γ_S(𝐔, 0))^{-1}`, with a constant `2c_1(¼, δ_I)N''C^U_invθ_𝒲 ≤ C^U_inv` for `γ` small; with the
family of `(x + Γ_S(𝐔, 0))^{-1}` the union has a constant of at most `2C^U_inv`. ... The terms are continuous in `x`, as
products of terms which are."

The families of `𝒲_κ = -Γ'_ι(x + Γ_S(𝐔, 0))^{-1}_j` and of their products are indexed by sets which do not depend
on `x`, and their walks are determined by their cubes (`RWalk.ext_cubes`), so that one index set and one walk serve
all `x`; the expansion is that of `inv_perturb_restricted`.
* `second_iii_core`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}

local notation "E" => (LBond S → Mat)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

/-- A composite of continuous-in-`x` operators along a list is continuous in `x`. -/
lemma continuousOn_foldr {X : Set ℝ} {α : Type*} (F : α → ℝ → E →L[ℂ] E)
    (hF : ∀ a, ContinuousOn (F a) X) (l : List α) :
    ContinuousOn (fun x => l.foldr (fun a T => (F a x).comp T) (ContinuousLinearMap.id ℂ E)) X := by
  induction l with
  | nil => exact continuousOn_const
  | cons a l ih => exact (hF a).clm_comp ih


include hG in
/-- **The family of `(x + Γ_S(𝐔, 𝐉))^{-1}`, uniformly in `x`**, from a family `(Γ'_ι)` of `Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0)` and a
family `(K₀(x)_j)` of `(x + Γ_S(𝐔, 0))^{-1}` on the `𝔤^c`-valued functions on `S`. -/
theorem second_iii_core (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (hRM : S.L ≤ S.R * S.L ^ S.mM)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {θ₁ C₀ δ : ℝ} (hδ : 0 < δ) (hC₀ : 0 ≤ C₀)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ RM)
    (hr2 : (S.toContSeq).r1 (1 / 2) (δ / 2 / 2) ≤ RM)
    (hr3 : (S.toContSeq).r1 (1 / 4) (δ / 2 / 2) ≤ RM)
    (hθ : (S.toContSeq).c1 (1 / 2) (δ / 2 / 2) * countN2 S.L RW *
      ((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ (0 : ℤ).natAbs * countN2 S.L RW * θ₁ * C₀) ≤ 1 / 2)
    (hsm : (S.toContSeq).c1 (1 / 4) (δ / 2 / 2) * (S.L : ℝ) ^ (0 : ℤ).natAbs * countN2 S.L RW * C₀ *
      (2 * ((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ (0 : ℤ).natAbs * countN2 S.L RW * θ₁ * C₀)) ≤ C₀)
    {I₁ : Type} {ω₁ : I₁ → RWalk hD RW} {b₁ : I₁ → ℝ} {K₁ : I₁ → Quad S N → E →L[ℂ] E}
    (hK₁ : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 θ₁ 0 δ ω₁ b₁ K₁)
    (X : Set ℝ) {x₀ : ℝ} (hx₀ : x₀ ∈ X) {J₀ : Type} {ω₀ : J₀ → RWalk hD RW} {b₀ : J₀ → ℝ}
    {K₀ : ℝ → J₀ → Quad S N → E →L[ℂ] E}
    (hK₀ : ∀ x ∈ X, IsWalkFamily G (dataKind S) (dataKind S) 𝔔 C₀ 0 δ ω₀ b₀ (K₀ x))
    (hc₀ : ∀ j Φ, ContinuousOn (fun x => K₀ x j Φ) X) :
    -- the family: the terms of `(x + Γ_S(𝐔, 0))^{-1}` and their products with the chains of `-Γ'·(x + Γ_S(𝐔, 0))^{-1}`
    let ωS := serW (prodW ω₁ ω₀)
    let Kx := fun x : ℝ => Sum.elim (K₀ x) (prodK (ω := ω₀) (ω' := ωS) (K₀ x)
      (serK (ω := prodW ω₁ ω₀) (prodK (ω := ω₁) (ω' := ω₀) (fun ι Φ => -K₁ ι Φ) (K₀ x))))
    ∃ b : J₀ ⊕ ProdIdx ω₀ ωS → ℝ,
      (∀ x ∈ X, IsWalkFamily G (dataKind S) (dataKind S) 𝔔 (2 * C₀) 0 (δ / 2 / 2 / 2) (Sum.elim ω₀ (prodW ω₀ ωS)) b
        (Kx x)) ∧
      (∀ j Φ, ContinuousOn (fun x => Kx x j Φ) X) ∧
      ((∀ ι Φ, PresLie G (K₁ ι Φ)) → (∀ x ∈ X, ∀ j Φ, PresLie G (K₀ x j Φ)) →
        ∀ x ∈ X, ∀ j Φ, PresLie G (Kx x j Φ)) ∧
      ∀ x ∈ X, ∀ Φ, Admissible hD RW 𝔔 Set.univ Φ →
        ∀ (R Dop Γ₀ Inv₀ : E →L[ℂ] E), R.comp R = R → R.comp Dop = Dop → Dop.comp R = Dop →
        (∀ ν c, Dop ν c ∈ G.lieC) → IsWalkExpansion K₁ Φ Dop → Inv₀ = R.comp (Inv₀.comp R) →
        (∀ μ : E, (∀ c, μ c ∈ G.lieC) → (∀ c, Inv₀ μ c ∈ G.lieC) ∧ Γ₀ (Inv₀ μ) = R μ ∧ Inv₀ (Γ₀ μ) = R μ) →
        IsWalkExpansion (K₀ x) Φ Inv₀ →
        ∃ Inv : E →L[ℂ] E, Inv = R.comp (Inv.comp R) ∧
          (∀ μ : E, (∀ c, μ c ∈ G.lieC) → (∀ c, Inv μ c ∈ G.lieC) ∧ (Γ₀ + Dop) (Inv μ) = R μ ∧
            Inv ((Γ₀ + Dop) μ) = R μ) ∧
          IsWalkExpansion (Kx x) Φ Inv := by
  intro ωS' Kx
  have dk := dataKind_isBlockNorm (N := N) S hRM
  have dk0 : ∀ U (f : E) y, 0 ≤ (dataKind S).blk U f y := dk.nonneg
  obtain ⟨hwi, hwii⟩ := walk_expansion_product (hD := hD) (RW := RW) G h28 hsep
  have hp0 : ∀ δ' : ℝ, 0 < δ' → 4 * |((0 : ℤ) : ℝ)| * Real.log S.L ≤ δ' * RM := fun δ' h => by
    simp only [Int.cast_zero, abs_zero, mul_zero, zero_mul]
    exact mul_nonneg h.le (Nat.cast_nonneg _)
  have hact : ∀ u (g : E), (dataKind S).act u (-g) = -(dataKind S).act u g := fun u g => by
    funext c
    simp [dataKind, Ad]
  have hK₁n := hK₁.neg_of_blockNorm dk hact
  set θW := (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ (0 : ℤ).natAbs * countN2 S.L RW * θ₁ * C₀ with hθW
  -- step 1: the terms `𝒲 = -Γ'_ι K₀(x)_j`
  have step1 := fun x (hx : x ∈ X) => hwi (dataKind S) (dataKind S) (dataKind S) dk dk dk 𝔔 θ₁ C₀ 0 0 δ
    ω₁ b₁ (fun ι Φ => -K₁ ι Φ) ω₀ b₀ (K₀ x) hK₁n (hK₀ x hx) hδ hr1 (hp0 δ hδ)
  obtain ⟨-, ωW', hcW, -, -⟩ := step1 x₀ hx₀
  let ωW := prodW ω₁ ω₀
  obtain rfl : ωW' = ωW := funext fun q => RWalk.ext_cubes (hcW q)
  let Wx := fun (x : ℝ) (q : {q : I₁ × J₀ // (ω₁ q.1).Linked (ω₀ q.2)}) (Φ : Quad S N) =>
    (-K₁ q.1.1 Φ).comp (K₀ x q.1.2 Φ)
  let bW := fun (q : {q : I₁ × J₀ // (ω₁ q.1).Linked (ω₀ q.2)}) =>
    (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ (0 : ℤ).natAbs * b₁ q.1.1 * b₀ q.1.2
  have hW : ∀ x ∈ X, IsWalkFamily G (dataKind S) (dataKind S) 𝔔 θW 0 (δ / 2) ωW bW (Wx x) := by
    intro x hx
    obtain ⟨-, ω', hc', hf', -⟩ := step1 x hx
    have e : ω' = ωW := funext fun q => RWalk.ext_cubes ((hc' q).trans (hcW q).symm)
    subst e
    exact hf'.congr_params rfl (by norm_num) rfl
  have hδ2 : 0 < δ / 2 := by linarith
  have hδ4 : 0 < δ / 2 / 2 := by linarith
  have hδ8 : 0 < δ / 2 / 2 / 2 := by linarith
  -- step 2: the products `𝒲_{κ₁}⋯𝒲_{κ_m}`
  have step2 := fun x (hx : x ∈ X) => hwii (dataKind S) dk 𝔔 θW (δ / 2) ωW bW (Wx x) (hW x hx) hδ2 hr2 hθ
  obtain ⟨ωS'', hcS, -, -⟩ := step2 x₀ hx₀
  let ωS := serW ωW
  obtain rfl : ωS'' = ωS := funext fun l => RWalk.ext_cubes (hcS l)
  let LS := {l : List {q : I₁ × J₀ // (ω₁ q.1).Linked (ω₀ q.2)} //
    l ≠ [] ∧ l.IsChain fun q q' => (ωW q).Linked (ωW q')}
  let bS := fun (l : LS) => (S.toContSeq).c1 (1 / 2) (δ / 2 / 2) ^ (l.1.length - 1) * (l.1.map bW).prod
  let Sx := fun (x : ℝ) (l : LS) (Φ : Quad S N) =>
    l.1.foldr (fun q T => (Wx x q Φ).comp T) (ContinuousLinearMap.id ℂ E)
  have hS : ∀ x ∈ X, IsWalkFamily G (dataKind S) (dataKind S) 𝔔 (2 * θW) 0 (δ / 2 / 2) ωS bS (Sx x) := by
    intro x hx
    obtain ⟨ω', hc', hf', -⟩ := step2 x hx
    have e : ω' = ωS := funext fun l => RWalk.ext_cubes ((hc' l).trans (hcS l).symm)
    subst e
    exact hf'
  -- step 3: their products with the terms of `(x + Γ_S(𝐔, 0))^{-1}`
  have step3 := fun x (hx : x ∈ X) => hwi (dataKind S) (dataKind S) (dataKind S) dk dk dk 𝔔 C₀ (2 * θW) 0 0
    (δ / 2 / 2) ω₀ b₀ (K₀ x) ωS bS (Sx x) ((hK₀ x hx).mono_rate dk0 (by linarith)) (hS x hx) hδ4 hr3
    (hp0 _ hδ4)
  obtain ⟨-, ωP', hcP, -, -⟩ := step3 x₀ hx₀
  let ωP := prodW ω₀ ωS
  obtain rfl : ωP' = ωP := funext fun q => RWalk.ext_cubes (hcP q)
  let Px := fun (x : ℝ) (q : {q : J₀ × LS // (ω₀ q.1).Linked (ωS q.2)}) (Φ : Quad S N) =>
    (K₀ x q.1.1 Φ).comp (Sx x q.1.2 Φ)
  let bP := fun (q : {q : J₀ × LS // (ω₀ q.1).Linked (ωS q.2)}) =>
    (S.toContSeq).c1 (1 / 4) (δ / 2 / 2) * (S.L : ℝ) ^ (0 : ℤ).natAbs * b₀ q.1.1 * bS q.1.2
  have hP : ∀ x ∈ X, IsWalkFamily G (dataKind S) (dataKind S) 𝔔
      ((S.toContSeq).c1 (1 / 4) (δ / 2 / 2) * (S.L : ℝ) ^ (0 : ℤ).natAbs * countN2 S.L RW * C₀ * (2 * θW)) 0
      (δ / 2 / 2 / 2) ωP bP (Px x) := by
    intro x hx
    obtain ⟨-, ω', hc', hf', -⟩ := step3 x hx
    have e : ω' = ωP := funext fun q => RWalk.ext_cubes ((hc' q).trans (hcP q).symm)
    subst e
    exact hf'.congr_params rfl (by norm_num) rfl
  -- step 4: the union with the terms of `(x + Γ_S(𝐔, 0))^{-1}`
  refine ⟨Sum.elim b₀ bP, fun x hx => ?_, fun j Φ => ?_, ?_, ?_⟩
  · have h := ((hK₀ x hx).mono_rate dk0 (by linarith : δ / 2 / 2 / 2 ≤ δ)).sumElim (hP x hx)
    exact h.mono_const (by linarith)
  · rcases j with j | q
    · exact hc₀ j Φ
    · exact (hc₀ q.1.1 Φ).clm_comp (continuousOn_foldr (fun q' x => Wx x q' Φ)
        (fun q' => continuousOn_const.clm_comp (hc₀ q'.1.2 Φ)) q.1.2.1)
  · -- the terms are operators of data
    intro h₁ h₀ x hx j Φ
    have hW : ∀ q : {q : I₁ × J₀ // (ω₁ q.1).Linked (ω₀ q.2)}, PresLie G (Wx x q Φ) := fun q =>
      presLie_comp (presLie_neg hG (h₁ q.1.1 Φ)) (h₀ x hx q.1.2 Φ)
    rcases j with j | q
    · exact h₀ x hx j Φ
    · exact presLie_comp (h₀ x hx q.1.1 Φ) (presLie_foldr (fun q' => Wx x q' Φ) hW q.1.2.1)
  · intro x hx Φ hΦ R Dop Γ₀ Inv₀ hRR hRD hDR hDl hDe hI₀ h₀ hIe
    have hDn : IsWalkExpansion (fun ι Φ => -K₁ ι Φ) Φ (-Dop) := fun f => by
      simpa using (hDe f).neg
    obtain ⟨-, -, -, -, hex1⟩ := step1 x hx
    have hWe := hex1 Φ (-Dop) Inv₀ hΦ hDn hIe
    obtain ⟨-, -, -, hex2⟩ := step2 x hx
    obtain ⟨Pop, hP1, hP2, hPe⟩ := hex2 Φ ((-Dop).comp Inv₀) hΦ hWe
    obtain ⟨-, -, -, -, hex3⟩ := step3 x hx
    have hPx := hex3 Φ Inv₀ (Pop - ContinuousLinearMap.id ℂ E) hΦ hIe hPe
    have hU := IsWalkExpansion.sum hIe hPx
    have eq : Inv₀ + Inv₀.comp (Pop - ContinuousLinearMap.id ℂ E) = Inv₀.comp Pop := by
      rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id]
      abel
    rw [ContinuousLinearMap.neg_comp] at hP1 hP2
    obtain ⟨h1, h2⟩ := inv_perturb_restricted hG R Dop Γ₀ Inv₀ Pop hRR hRD hDR hDl hI₀ h₀ hP1 hP2
    refine ⟨Inv₀.comp Pop, h1, h2, ?_⟩
    rw [← eq]
    exact hU

end WalkFamilies
end CoreLean

end
