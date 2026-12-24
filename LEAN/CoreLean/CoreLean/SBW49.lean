module

public import CoreLean.SBW48
public import CoreLean.WalkCalculusFinal

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: products of three families with restrictions

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "the family of `R_C`" (l. 9944): "The first sum is expanded by
Lemma `walk-calculus`(ii) with `n = 3`, … the restrictions `1_{Y_0} = 1 - χ_□` and `1_{Y_3}` …, and `D = M_w/L³` …. The
second and the third are expanded in the same way …, the restrictions depending on the index `□` of the last factor
only." `prod3` is `walk_calculus_T`(ii) for three families of sources with the restrictions `Y₀(ι₂)`, `Y₃(ι₂)` at the two
ends depending on the index of the last factor: the products of the linked triples form a family at the rate `δ/2`, and
at the rate `δ/4` with the factor `e^{-δD/4}` if the points of `Y₀` and of `Y₃` are at the distance at least `D`; and,
for a finite set of indices of the last factor, they are an expansion of `Σ_{ι₂}1_{Y₀(ι₂)}K₀K₁K₂(ι₂)1_{Y₃(ι₂)}` wherever
the three families are expansions of `K₀`, `K₁` and the `K₂(ι₂)` are the terms. The expansion is formed, for each `ι₂`,
from `walk_calculus_T`(ii) applied with the family of the last factor replaced by its term at `ι₂` (`IsWalkFamily.single`),
and added over `ι₂`.
* `optR`, `dep3`, `cat3`, `cat3_cubes`, `prod3`. -/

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

/-- The restriction to the blocks of the points of `Y`, or the identity. -/
def optR (S : SeqDom) (N : ℕ) : Option (Set (Bp S)) →
    ((Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ))
  | none => ContinuousLinearMap.id ℂ _
  | some Ys => restCLM S N (⋃ y ∈ Ys, (blockOf y : Set (Site (SequenceAverages.N0 S))))

/-- The three index sets as a family over `Fin 3`. -/
abbrev I3 (I0 I1 I2 : Type) : Fin 3 → Type := ![I0, I1, I2]

/-- A function on each of three index sets, as a dependent function over `Fin 3`. -/
def dep3 {I0 I1 I2 : Type} {β : Type*} (f0 : I0 → β) (f1 : I1 → β) (f2 : I2 → β) :
    ∀ i : Fin 3, I3 I0 I1 I2 i → β :=
  fun i => Fin.cases (motive := fun i => I3 I0 I1 I2 i → β) f0
    (fun j => Fin.cases (motive := fun j : Fin 2 => I3 I0 I1 I2 j.succ → β) f1
      (fun k => Fin.cases (motive := fun k : Fin 1 => I3 I0 I1 I2 k.succ.succ → β) f2 (fun l => l.elim0) k) j) i

/-- An element of each of three index sets, as a dependent function over `Fin 3`. -/
def el3 {I0 I1 I2 : Type} (a0 : I0) (a1 : I1) (a2 : I2) : ∀ i : Fin 3, I3 I0 I1 I2 i :=
  fun i => Fin.cases (motive := fun i => I3 I0 I1 I2 i) a0
    (fun j => Fin.cases (motive := fun j : Fin 2 => I3 I0 I1 I2 j.succ) a1
      (fun k => Fin.cases (motive := fun k : Fin 1 => I3 I0 I1 I2 k.succ.succ) a2 (fun l => l.elim0) k) j) i

/-- The restrictions at the four levels of a product of three factors: `Y₀`, `Y₃` at the ends, none inside. -/
def Y4 {I0 I1 I2 : Type} (Y0 Y3 : I2 → Option (Set (Bp S))) (ι : ∀ i : Fin 3, I3 I0 I1 I2 i) :
    Fin 4 → Option (Set (Bp S)) :=
  fun l => if l = 0 then Y0 (ι 2) else if l = 3 then Y3 (ι 2) else none

lemma source_rest_rest (X X' : Set Fine) (f : Fine → Mat) :
    (sourceKind (N := N) (S := S)).rest X ((sourceKind (N := N) (S := S)).rest X' f) =
      (sourceKind (N := N) (S := S)).rest X' ((sourceKind (N := N) (S := S)).rest X f) := by
  funext x
  show (if x ∈ X then (if x ∈ X' then f x else 0) else 0) = (if x ∈ X' then (if x ∈ X then f x else 0) else 0)
  by_cases h1 : x ∈ X <;> by_cases h2 : x ∈ X' <;> simp [h1, h2]

lemma source_rest_act (X : Set Fine) (u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ) (f : Fine → Mat) :
    (sourceKind (N := N) (S := S)).rest X ((sourceKind (N := N) (S := S)).act u f) =
      (sourceKind (N := N) (S := S)).act u ((sourceKind (N := N) (S := S)).rest X f) := by
  funext x
  show (if x ∈ X then Ad (u x) (f x) else 0) = Ad (u x) (if x ∈ X then f x else 0)
  by_cases h1 : x ∈ X <;> simp [h1, Ad]

variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}

omit [NeZero N] in
/-- A family with equal constants, numbers and terms. -/
lemma IsWalkFamily.recast {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {G : GaugeGroup N} {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] {κ₁ : ObjKind (S := S) E₁}
    {κ₂ : ObjKind (S := S) E₂} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B B' : ℝ} {p p' : ℤ}
    {δ : ℝ} {I : Type*} {ω : I → RWalk hD RW} {b b' : I → ℝ} {K K' : I → Quad S N → E₁ →L[ℂ] E₂}
    (h : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) (hB : B = B') (hp : p = p') (hb : ∀ ι, b ι = b' ι)
    (hK : ∀ ι Φ, K ι Φ = K' ι Φ) : IsWalkFamily G κ₁ κ₂ 𝔔 B' p' δ ω b' K' := by
  have hb' : b = b' := funext hb
  have hK' : K = K' := funext fun ι => funext fun Φ => hK ι Φ
  subst hB hp hb' hK'
  exact h

/-- The product `1_{Y₀}K₀K₁K₂1_{Y₃}` of three maps with the restrictions at the ends. -/
def prod3op (Y0 Y3 : Option (Set (Bp S))) (A0 A1 A2 : Op) : Op :=
  (optR S N Y0).comp (A0.comp (A1.comp (A2.comp (optR S N Y3))))

/-- The linked triples of indices. -/
abbrev Lk3 {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {I0 I1 I2 : Type} (ω0 : I0 → RWalk hD RW) (ω1 : I1 → RWalk hD RW)
    (ω2 : I2 → RWalk hD RW) : Type :=
  {ι : ∀ i : Fin 3, I3 I0 I1 I2 i // ∀ i j : Fin 3, j.1 = i.1 + 1 →
    ((dep3 ω0 ω1 ω2) i (ι i)).Linked ((dep3 ω0 ω1 ω2) j (ι j))}

/-- **The walk of a linked triple**: the concatenation of its three walks. -/
def cat3 {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {I0 I1 I2 : Type} {ω0 : I0 → RWalk hD RW} {ω1 : I1 → RWalk hD RW}
    {ω2 : I2 → RWalk hD RW} (j : Lk3 ω0 ω1 ω2) : RWalk hD RW :=
  (ω0 (j.1 0)).append (RWalk.compose (j.2 1 2 rfl)) (by rw [RWalk.compose_first]; exact linked_junction (j.2 0 1 rfl))

lemma cat3_cubes {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {I0 I1 I2 : Type} {ω0 : I0 → RWalk hD RW}
    {ω1 : I1 → RWalk hD RW} {ω2 : I2 → RWalk hD RW} (j : Lk3 ω0 ω1 ω2) :
    (cat3 j).cubes = (ω0 (j.1 0)).cubes ++ ((ω1 (j.1 1)).cubes ++ (ω2 (j.1 2)).cubes) := rfl

omit [NeZero N] in
lemma chainComp3_eq {I0 I1 I2 : Type} (Y0 Y3 : I2 → Option (Set (Bp S))) (ι : ∀ i : Fin 3, I3 I0 I1 I2 i)
    (K : Fin 3 → Op) :
    chainComp 3 (fun _ => Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)
      (fun l => match Y4 Y0 Y3 ι l with
        | none => ContinuousLinearMap.id ℂ _
        | some Ys => restCLM S N (⋃ y ∈ Ys, (blockOf y : Set Fine))) K =
      prod3op (Y0 (ι 2)) (Y3 (ι 2)) (K 0) (K 1) (K 2) := by
  ext f x
  rfl

/-- **Products of three families of sources with restrictions at the ends** (`walk_calculus_T`(ii), `n = 3`): the
family of the linked triples, and with the separation `D` of the two restriction sets. -/
theorem prod3_fam (G : GaugeGroup N) (hD : GridDirichlet S hM hR ΩD) (RW : ℕ) (h28 : 28 ≤ S.L)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ Sc : ℝ} (hδ : 0 < δ) (hSc : 0 ≤ Sc)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 4 * Sc * Real.log S.L ≤ δ * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {I0 I1 I2 : Type}
    {ω0 : I0 → RWalk hD RW} {b0 : I0 → ℝ} {K0 : I0 → Quad S N → Op} {B0 : ℝ} {p0 : ℤ}
    {ω1 : I1 → RWalk hD RW} {b1 : I1 → ℝ} {K1 : I1 → Quad S N → Op} {B1 : ℝ} {p1 : ℤ}
    {ω2 : I2 → RWalk hD RW} {b2 : I2 → ℝ} {K2 : I2 → Quad S N → Op} {B2 : ℝ} {p2 : ℤ}
    (h0 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 B0 p0 δ ω0 b0 K0)
    (h1 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 B1 p1 δ ω1 b1 K1)
    (h2 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 B2 p2 δ ω2 b2 K2)
    (hp1 : |(((p1 + p2 : ℤ)) : ℝ)| ≤ Sc) (hp2 : |((p2 : ℤ) : ℝ)| ≤ Sc)
    (Y0 Y3 : I2 → Option (Set (Bp S))) :
      let c := (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc
      let bJ := fun j : Lk3 ω0 ω1 ω2 => c ^ 2 * (b0 (j.1 0) * b1 (j.1 1) * b2 (j.1 2))
      let KJ := fun (j : Lk3 ω0 ω1 ω2) (Φ : Quad S N) =>
        prod3op (Y0 (j.1 2)) (Y3 (j.1 2)) (K0 (j.1 0) Φ) (K1 (j.1 1) Φ) (K2 (j.1 2) Φ)
      IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 ((c * countN2 S.L RW) ^ 2 * (B0 * B1 * B2))
        (p0 + p1 + p2) (δ / 2) cat3 bJ KJ ∧
      ∀ D : ℝ, 0 ≤ D → (∀ i2 (y y' : Bp S), inOpt (Y0 i2) y → inOpt (Y3 i2) y' → D ≤ S.dF y.1 y'.1) →
        IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔
          (Real.exp (-(δ * D / 4)) * ((c * countN2 S.L RW) ^ 2 * (B0 * B1 * B2))) (p0 + p1 + p2) (δ / 4) cat3
          (fun j => Real.exp (-(δ * D / 4)) * bJ j) KJ := by
  obtain ⟨-, hii⟩ := walk_calculus_T G hD RW h28
  have hfam : ∀ i : Fin 3, IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 (![B0, B1, B2] i)
      (![p0, p1, p2] i) δ (dep3 ω0 ω1 ω2 i) (dep3 b0 b1 b2 i) (dep3 K0 K1 K2 i) := by
    intro i
    fin_cases i
    exacts [h0, h1, h2]
  have hp : ∀ i : Fin 3, 1 ≤ i.1 →
      |((∑ j ∈ Finset.univ.filter (fun j : Fin 3 => i ≤ j), ![p0, p1, p2] j : ℤ) : ℝ)| ≤ Sc := by
    intro i hi
    fin_cases i
    · simp at hi
    · have : (Finset.univ.filter (fun j : Fin 3 => (1 : Fin 3) ≤ j)) = {1, 2} := by decide
      simp only [Fin.mk_one, this]
      rw [Finset.sum_pair (by decide)]
      simpa using hp1
    · have : (Finset.univ.filter (fun j : Fin 3 => (2 : Fin 3) ≤ j)) = {2} := by decide
      simp only [Fin.reduceFinMk, this, Finset.sum_singleton]
      simpa using hp2
  have hY : ∀ (ι : ∀ i : Fin 3, I3 I0 I1 I2 i) (l : Fin 4), (Y4 Y0 Y3 ι l).isSome →
      (sourceKind (N := N) (S := S)).RestrictsBlocks ∧
      (∀ X X' f, (sourceKind (N := N) (S := S)).rest X ((sourceKind (N := N) (S := S)).rest X' f) =
        (sourceKind (N := N) (S := S)).rest X' ((sourceKind (N := N) (S := S)).rest X f)) ∧
      ∀ X (u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ) f,
        (sourceKind (N := N) (S := S)).rest X ((sourceKind (N := N) (S := S)).act u f) =
          (sourceKind (N := N) (S := S)).act u ((sourceKind (N := N) (S := S)).rest X f) :=
    fun _ _ _ => ⟨source_restrictsBlocks, source_rest_rest, source_rest_act⟩
  obtain ⟨-, ω', hcub, hF, hSep, -⟩ := hii hsep 3 (by norm_num) δ Sc hδ hSc hr1 hlog
    (E := fun _ => Fine → Mat) (κ := fun _ => sourceKind) (fun _ X => restCLM S N X)
    (fun _ X f => restCLM_eq X f) (fun _ => sourceKind_isBlockNorm) 𝔔 ![B0, B1, B2] ![p0, p1, p2]
    (I := I3 I0 I1 I2) (dep3 ω0 ω1 ω2) (dep3 b0 b1 b2) (dep3 K0 K1 K2) hfam hp (Y4 Y0 Y3) hY
  -- the walks of `walk_calculus_T`(ii) are the concatenations
  have hω : ω' = cat3 := funext fun j => RWalk.ext_cubes (by
    rw [hcub j]
    simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil]
    rfl)
  subst hω
  refine ⟨?_, fun D hD0 hYD => ?_⟩
  · refine hF.recast ?_ ?_ (fun j => ?_) (fun j Φ => chainComp3_eq Y0 Y3 j.1 _)
    · simp [Fin.prod_univ_three]
    · simp [Fin.sum_univ_three]
    · simp [Fin.prod_univ_three]
      exact Or.inl rfl
  · have h := hSep 0 3 D (by decide) hD0 fun ι y y' hy hy' => hYD (ι.1 2) y y' hy hy'
    refine h.recast ?_ ?_ (fun j => ?_) (fun j Φ => chainComp3_eq Y0 Y3 j.1 _)
    · simp [Fin.prod_univ_three]
    · simp [Fin.sum_univ_three]
    · simp [Fin.prod_univ_three]
      exact Or.inl rfl

end WalkFamilies
end CoreLean

end
