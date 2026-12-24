module

public import CoreLean.SBW50

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: products of two families with restrictions

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "the family of `R_C`" (l. 9944): the third sum
`χ_□Q'G'𝒵'_□` "is expanded in the same way with `n = 2`". `prod2_fam` and `prod2_exp` are `prod3_fam` and `prod3_exp`
for two factors: `walk_calculus_T`(ii) with `n = 2`, the restrictions `Y₀(ι₁)`, `Y₂(ι₁)` at the ends depending on the
index of the last factor; the expansion is formed for each value of the last index with the last family replaced by its
term there (`IsWalkFamily.single`), and added.
* `I2t`, `dep2`, `el2`, `Y3l`, `prod2op`, `Lk2`, `cat2`, `cat2_cubes`, `prod2_fam`, `prod2_exp`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge WalkLocal PartitionUnity SmallFieldBlocks
open scoped Classical

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
  (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)

/-- The two index sets as a family over `Fin 2`. -/
abbrev I2t (I0 I1 : Type) : Fin 2 → Type := ![I0, I1]

/-- A function on each of two index sets, as a dependent function over `Fin 2`. -/
def dep2 {I0 I1 : Type} {β : Type*} (f0 : I0 → β) (f1 : I1 → β) : ∀ i : Fin 2, I2t I0 I1 i → β :=
  fun i => Fin.cases (motive := fun i => I2t I0 I1 i → β) f0
    (fun j => Fin.cases (motive := fun j : Fin 1 => I2t I0 I1 j.succ → β) f1 (fun l => l.elim0) j) i

/-- An element of each of two index sets, as a dependent function over `Fin 2`. -/
def el2 {I0 I1 : Type} (a0 : I0) (a1 : I1) : ∀ i : Fin 2, I2t I0 I1 i :=
  fun i => Fin.cases (motive := fun i => I2t I0 I1 i) a0
    (fun j => Fin.cases (motive := fun j : Fin 1 => I2t I0 I1 j.succ) a1 (fun l => l.elim0) j) i

/-- The restrictions at the three levels of a product of two factors. -/
def Y3l {I0 I1 : Type} (Y0 Y2 : I1 → Option (Set (Bp S))) (ι : ∀ i : Fin 2, I2t I0 I1 i) :
    Fin 3 → Option (Set (Bp S)) :=
  fun l => if l = 0 then Y0 (ι 1) else if l = 2 then Y2 (ι 1) else none

/-- The product `1_{Y₀}K₀K₁1_{Y₂}`. -/
def prod2op (Y0 Y2 : Option (Set (Bp S))) (A0 A1 : Op) : Op :=
  (optR S N Y0).comp (A0.comp (A1.comp (optR S N Y2)))

omit [NeZero N] in
lemma prod2op_zero (Y0 Y2 : Option (Set (Bp S))) (A0 : Op) : prod2op (N := N) Y0 Y2 A0 0 = 0 := by
  ext f x
  simp [prod2op]

omit [NeZero N] in
lemma prod2op_zero0 (Y0 Y2 : Option (Set (Bp S))) (A1 : Op) : prod2op (N := N) Y0 Y2 0 A1 = 0 := by
  ext f x
  simp [prod2op]

variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}

/-- The linked pairs of indices. -/
abbrev Lk2 {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {I0 I1 : Type} (ω0 : I0 → RWalk hD RW) (ω1 : I1 → RWalk hD RW) :
    Type :=
  {ι : ∀ i : Fin 2, I2t I0 I1 i // ∀ i j : Fin 2, j.1 = i.1 + 1 → ((dep2 ω0 ω1) i (ι i)).Linked ((dep2 ω0 ω1) j (ι j))}

/-- **The walk of a linked pair**: the concatenation of its two walks. -/
def cat2 {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {I0 I1 : Type} {ω0 : I0 → RWalk hD RW} {ω1 : I1 → RWalk hD RW}
    (j : Lk2 ω0 ω1) : RWalk hD RW :=
  RWalk.compose (j.2 0 1 rfl)

lemma cat2_cubes {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {I0 I1 : Type} {ω0 : I0 → RWalk hD RW}
    {ω1 : I1 → RWalk hD RW} (j : Lk2 ω0 ω1) : (cat2 j).cubes = (ω0 (j.1 0)).cubes ++ (ω1 (j.1 1)).cubes := rfl

omit [NeZero N] in
lemma chainComp2_eq {I0 I1 : Type} (Y0 Y2 : I1 → Option (Set (Bp S))) (ι : ∀ i : Fin 2, I2t I0 I1 i)
    (K : Fin 2 → Op) :
    chainComp 2 (fun _ => Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)
      (fun l => match Y3l Y0 Y2 ι l with
        | none => ContinuousLinearMap.id ℂ _
        | some Ys => restCLM S N (⋃ y ∈ Ys, (blockOf y : Set Fine))) K =
      prod2op (Y0 (ι 1)) (Y2 (ι 1)) (K 0) (K 1) := by
  ext f x
  rfl

/-- **Products of two families of sources with restrictions at the ends** (`walk_calculus_T`(ii), `n = 2`). -/
theorem prod2_fam (G : GaugeGroup N) (hD : GridDirichlet S hM hR ΩD) (RW : ℕ) (h28 : 28 ≤ S.L)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ Sc : ℝ} (hδ : 0 < δ) (hSc : 0 ≤ Sc)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 4 * Sc * Real.log S.L ≤ δ * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {I0 I1 : Type}
    {ω0 : I0 → RWalk hD RW} {b0 : I0 → ℝ} {K0 : I0 → Quad S N → Op} {B0 : ℝ} {p0 : ℤ}
    {ω1 : I1 → RWalk hD RW} {b1 : I1 → ℝ} {K1 : I1 → Quad S N → Op} {B1 : ℝ} {p1 : ℤ}
    (h0 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 B0 p0 δ ω0 b0 K0)
    (h1 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 B1 p1 δ ω1 b1 K1)
    (hp1 : |((p1 : ℤ) : ℝ)| ≤ Sc) (Y0 Y2 : I1 → Option (Set (Bp S))) :
      IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔
        ((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc * countN2 S.L RW * (B0 * B1)) (p0 + p1) (δ / 2) (cat2 (ω0 := ω0) (ω1 := ω1))
        (fun j => (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc * (b0 (j.1 0) * b1 (j.1 1)))
        (fun j Φ => prod2op (Y0 (j.1 1)) (Y2 (j.1 1)) (K0 (j.1 0) Φ) (K1 (j.1 1) Φ)) := by
  obtain ⟨-, hii⟩ := walk_calculus_T G hD RW h28
  have hfam : ∀ i : Fin 2, IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 (![B0, B1] i)
      (![p0, p1] i) δ (dep2 ω0 ω1 i) (dep2 b0 b1 i) (dep2 K0 K1 i) := by
    intro i
    fin_cases i
    exacts [h0, h1]
  have hp : ∀ i : Fin 2, 1 ≤ i.1 →
      |((∑ j ∈ Finset.univ.filter (fun j : Fin 2 => i ≤ j), ![p0, p1] j : ℤ) : ℝ)| ≤ Sc := by
    intro i hi
    fin_cases i
    · simp at hi
    · have : (Finset.univ.filter (fun j : Fin 2 => (1 : Fin 2) ≤ j)) = {1} := by decide
      simp only [Fin.mk_one, this, Finset.sum_singleton]
      simpa using hp1
  have hY : ∀ (ι : ∀ i : Fin 2, I2t I0 I1 i) (l : Fin 3), (Y3l Y0 Y2 ι l).isSome →
      (sourceKind (N := N) (S := S)).RestrictsBlocks ∧
      (∀ X X' f, (sourceKind (N := N) (S := S)).rest X ((sourceKind (N := N) (S := S)).rest X' f) =
        (sourceKind (N := N) (S := S)).rest X' ((sourceKind (N := N) (S := S)).rest X f)) ∧
      ∀ X (u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ) f,
        (sourceKind (N := N) (S := S)).rest X ((sourceKind (N := N) (S := S)).act u f) =
          (sourceKind (N := N) (S := S)).act u ((sourceKind (N := N) (S := S)).rest X f) :=
    fun _ _ _ => ⟨source_restrictsBlocks, source_rest_rest, source_rest_act⟩
  obtain ⟨-, ω', hcub, hF, -, -⟩ := hii hsep 2 le_rfl δ Sc hδ hSc hr1 hlog
    (E := fun _ => Fine → Mat) (κ := fun _ => sourceKind) (fun _ X => restCLM S N X)
    (fun _ X f => restCLM_eq X f) (fun _ => sourceKind_isBlockNorm) 𝔔 ![B0, B1] ![p0, p1]
    (I := I2t I0 I1) (dep2 ω0 ω1) (dep2 b0 b1) (dep2 K0 K1) hfam hp (Y3l Y0 Y2) hY
  -- the walks of `walk_calculus_T`(ii) are the concatenations
  have hω : ω' = cat2 := funext fun j => RWalk.ext_cubes (by
    rw [hcub j]
    simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil]
    rfl)
  subst hω
  refine hF.recast ?_ ?_ (fun j => ?_) (fun j Φ => chainComp2_eq Y0 Y2 j.1 _)
  · simp [Fin.prod_univ_two]
  · simp [Fin.sum_univ_two]
  · simp [Fin.prod_univ_two]
    exact Or.inl rfl

/-- **The expansion of a product of two families with restrictions depending on the last index.** -/
theorem prod2_exp (G : GaugeGroup N) (hD : GridDirichlet S hM hR ΩD) (RW : ℕ) (h28 : 28 ≤ S.L)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ Sc : ℝ} (hδ : 0 < δ) (hSc : 0 ≤ Sc)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 4 * Sc * Real.log S.L ≤ δ * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {I0 I1 : Type} [Fintype I1]
    {ω0 : I0 → RWalk hD RW} {b0 : I0 → ℝ} {K0 : I0 → Quad S N → Op} {B0 : ℝ} {p0 : ℤ}
    {ω1 : I1 → RWalk hD RW} {b1 : I1 → ℝ} {K1 : I1 → Quad S N → Op} {B1 : ℝ} {p1 : ℤ}
    (h0 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 B0 p0 δ ω0 b0 K0)
    (h1 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 B1 p1 δ ω1 b1 K1)
    (hp1 : |((p1 : ℤ) : ℝ)| ≤ Sc) (Y0 Y2 : I1 → Option (Set (Bp S))) (Φ : Quad S N) (Op0 : Op)
    (hΦ : Admissible hD RW 𝔔 Set.univ Φ) (he0 : IsWalkExpansion K0 Φ Op0) :
    IsWalkExpansion (fun (j : Lk2 ω0 ω1) (Φ : Quad S N) =>
        prod2op (Y0 (j.1 1)) (Y2 (j.1 1)) (K0 (j.1 0) Φ) (K1 (j.1 1) Φ)) Φ
      (∑ i1, prod2op (Y0 i1) (Y2 i1) Op0 (K1 i1 Φ)) := by
  intro f
  rcases isEmpty_or_nonempty I0 with hI0 | hn0
  · haveI : IsEmpty (Lk2 ω0 ω1) := ⟨fun j => hI0.false (j.1 0)⟩
    have hz : Op0 = 0 := by
      ext g x
      have := (he0 g).unique hasSum_empty
      rw [this]
      rfl
    simp only [hz, prod2op_zero0, Finset.sum_const_zero, ContinuousLinearMap.zero_apply]
    exact hasSum_empty
  obtain ⟨a0⟩ := hn0
  obtain ⟨-, hii⟩ := walk_calculus_T G hD RW h28
  have hfib : ∀ i₀ : I1, HasSum (fun j : Lk2 ω0 ω1 =>
      prod2op (Y0 i₀) (Y2 i₀) (K0 (j.1 0) Φ) (if j.1 1 = i₀ then K1 (j.1 1) Φ else 0) f)
      (prod2op (Y0 i₀) (Y2 i₀) Op0 (K1 i₀ Φ) f) := by
    intro i₀
    have h1s := h1.single i₀
    have hfam : ∀ i : Fin 2, IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 (![B0, B1] i)
        (![p0, p1] i) δ (dep2 ω0 ω1 i) (dep2 b0 (fun ι => if ι = i₀ then b1 ι else 0) i)
        (dep2 K0 (fun ι Φ => if ι = i₀ then K1 ι Φ else 0) i) := by
      intro i
      fin_cases i
      exacts [h0, h1s]
    have hp : ∀ i : Fin 2, 1 ≤ i.1 →
        |((∑ j ∈ Finset.univ.filter (fun j : Fin 2 => i ≤ j), ![p0, p1] j : ℤ) : ℝ)| ≤ Sc := by
      intro i hi
      fin_cases i
      · simp at hi
      · have : (Finset.univ.filter (fun j : Fin 2 => (1 : Fin 2) ≤ j)) = {1} := by decide
        simp only [Fin.mk_one, this, Finset.sum_singleton]
        simpa using hp1
    let Yc : (∀ i : Fin 2, I2t I0 I1 i) → Fin 3 → Option (Set (Bp S)) :=
      fun _ l => if l = 0 then Y0 i₀ else if l = 2 then Y2 i₀ else none
    have hY : ∀ (ι : ∀ i : Fin 2, I2t I0 I1 i) (l : Fin 3), (Yc ι l).isSome →
        (sourceKind (N := N) (S := S)).RestrictsBlocks ∧
        (∀ X X' f, (sourceKind (N := N) (S := S)).rest X ((sourceKind (N := N) (S := S)).rest X' f) =
          (sourceKind (N := N) (S := S)).rest X' ((sourceKind (N := N) (S := S)).rest X f)) ∧
        ∀ X (u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ) f,
          (sourceKind (N := N) (S := S)).rest X ((sourceKind (N := N) (S := S)).act u f) =
            (sourceKind (N := N) (S := S)).act u ((sourceKind (N := N) (S := S)).rest X f) :=
      fun _ _ _ => ⟨source_restrictsBlocks, source_rest_rest, source_rest_act⟩
    obtain ⟨-, -, -, -, -, hE⟩ := hii hsep 2 le_rfl δ Sc hδ hSc hr1 hlog
      (E := fun _ => Fine → Mat) (κ := fun _ => sourceKind) (fun _ X => restCLM S N X)
      (fun _ X f => restCLM_eq X f) (fun _ => sourceKind_isBlockNorm) 𝔔 ![B0, B1] ![p0, p1]
      (I := I2t I0 I1) (dep2 ω0 ω1) (dep2 b0 (fun ι => if ι = i₀ then b1 ι else 0))
      (dep2 K0 (fun ι Φ => if ι = i₀ then K1 ι Φ else 0)) hfam hp Yc hY
    have hsingle : IsWalkExpansion (fun (ι : I1) (Φ : Quad S N) => if ι = i₀ then K1 ι Φ else 0) Φ (K1 i₀ Φ) := by
      intro g
      have e : (fun ι : I1 => (if ι = i₀ then K1 ι Φ else 0) g) = fun ι => if ι = i₀ then K1 i₀ Φ g else 0 :=
        funext fun ι => by
          by_cases hι : ι = i₀
          · subst hι
            simp
          · simp [hι]
      show HasSum (fun ι : I1 => (if ι = i₀ then K1 ι Φ else 0) g) (K1 i₀ Φ g)
      rw [e]
      exact hasSum_ite_eq i₀ _
    have hKop : ∀ i : Fin 2, IsWalkExpansion (dep2 K0 (fun ι Φ => if ι = i₀ then K1 ι Φ else 0) i) Φ
        (![Op0, K1 i₀ Φ] i) := by
      intro i
      fin_cases i
      · exact he0
      · exact hsingle
    have hX := (hE Φ ![Op0, K1 i₀ Φ] hΦ hKop).2 (fun _ _ _ => rfl) (el2 a0 i₀) f
    convert hX using 1
    · funext j
      rfl
    · rfl
  have hs := hasSum_sum (s := Finset.univ) fun i₀ _ => hfib i₀
  rw [ContinuousLinearMap.sum_apply]
  convert hs using 1
  funext j
  have hj : ∀ i₀ : I1, i₀ ≠ (show I1 from j.1 1) → prod2op (Y0 i₀) (Y2 i₀) (K0 (j.1 0) Φ)
      (if (show I1 from j.1 1) = i₀ then K1 (j.1 1) Φ else 0) f = 0 := fun i₀ hne => by
    split_ifs with h
    · exact absurd h (Ne.symm hne)
    · rw [prod2op_zero, ContinuousLinearMap.zero_apply]
  exact ((Finset.sum_eq_single (show I1 from j.1 1) (fun i₀ _ hne => hj i₀ hne)
    (fun h => absurd (Finset.mem_univ _) h)).trans
      (congrArg (fun T => prod2op (Y0 (j.1 1)) (Y2 (j.1 1)) (K0 (j.1 0) Φ) T f) (if_pos rfl))).symm

end WalkFamilies
end CoreLean

end
