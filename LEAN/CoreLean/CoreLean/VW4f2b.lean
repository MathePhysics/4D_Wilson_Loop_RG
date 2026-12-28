module

public import CoreLean.VW4d2
public import CoreLean.VW4f1

@[expose] public section

/-! # `lem:vertex-walks`(ii): the family with the terms of the same index summed

BALABAN_CORE.tex, proof of `lem:vertex-walks`(ii) (l. 10215–10249). The family consists of
* `𝓜_□λ_ι(A)` (products of the terms (c) with the family of `λ_A`);
* `(0, G'^T_ωθ_□(λ_ι(A)), 0)` for the triples `(ω, □, ι)`: the sum, for each triple, of the products of the families
  `T₂` (`lem:transposed-walks`(ii)), `T₃^μ` (`lem:scalar-walk-expansion`(ii)), `T₄` (`lem:transposed-walks`(iii))
  with the terms (e) and (d) and with the family of `λ_A` — "the sums of the terms with the same index form a family
  with the sums of the numbers and of the constants" (`IsWalkFamily.add_same`);
* `(0, G'^T_ωθ_□(A), 0)` for the pairs `(ω, □)`, summed in the same way;
* `-𝒞P𝒮` applied to the terms of the last two items.
`vw_ii_grouped` builds this family from abstract families of the factors with explicit index sets and walks (the
walks of `T₂`, `T₃^μ`, `T₄` the same `ω_T`, those of the terms of one cube the same `ω_Q`), proves that it is an
expansion of `vwgOp` where the factors are expansions, and that the `1`-form of every term is the same at two
quadruples related by `Rel` once this holds for the terms (c) and for the sums of the summands of one index
(`hMJ`, `hthL`, `hthA`) and the other factors are the same (`hΛU`, `hPU`, `hCU`, `hSU`).
* `IsMid`, `divKind_mid_add_le`, `divKind_act_add`, `vwgC`, `vwgOp`, `vw_ii_grouped`. -/

open scoped Matrix.Norms.L2Operator
open Complex

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ} {G : GaugeGroup N}
  {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "F0" => Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "E3" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

/-- A source in divergence form with only a `0`-form. -/
def IsMid (s : E3) : Prop := s.1 = 0 ∧ s.2.2 = 0

omit [NeZero N] in
lemma IsMid.add {s s' : E3} (h : IsMid s) (h' : IsMid s') : IsMid (s + s') :=
  ⟨by rw [Prod.fst_add, h.1, h'.1, add_zero], by rw [Prod.snd_add, Prod.snd_add, h.2, h'.2, add_zero]⟩

omit [NeZero N] in
lemma IsMid.eq {s : E3} (h : IsMid s) : s = (0, s.2.1, 0) := Prod.ext h.1 (Prod.ext rfl h.2)

lemma divKind_mid_add_le (β : ℝ) (U : Config N (SequenceAverages.N0 S)) {s s' : E3} (h : IsMid s) (h' : IsMid s')
    (y : Bp S) :
    (divKind (N := N) (S := S) β).blk U (s + s') y ≤
      (divKind (N := N) (S := S) β).blk U s y + (divKind (N := N) (S := S) β).blk U s' y := by
  rw [(h.add h').eq, h.eq, h'.eq]
  simpa using divKind_psi_add_le β U s.2.1 s'.2.1 y

omit [NeZero N] in
lemma divKind_act_add (β : ℝ) (u : Fine → GLN) (s s' : E3) :
    (divKind (N := N) (S := S) β).act u (s + s') =
      (divKind (N := N) (S := S) β).act u s + (divKind (N := N) (S := S) β).act u s' := by
  refine Prod.ext (funext fun μ => funext fun ν => funext fun x => ?_)
    (Prod.ext (funext fun x => ?_) (funext fun μ => funext fun x => ?_))
  · change Ad (u x) (s.1 μ ν x + s'.1 μ ν x) = Ad (u x) (s.1 μ ν x) + Ad (u x) (s'.1 μ ν x); rw [Ad_add]
  · change Ad (u x) (s.2.1 x + s'.2.1 x) = Ad (u x) (s.2.1 x) + Ad (u x) (s'.2.1 x); rw [Ad_add]
  · change Ad (u x) (s.2.2 μ x + s'.2.2 μ x) = Ad (u x) (s.2.2 μ x) + Ad (u x) (s'.2.2 μ x); rw [Ad_add]

/-- **The constant of the grouped family of (ii)**. -/
def vwgC (S : SeqDom) (RW : ℕ) (δ Bx By : ℝ) : ℝ :=
  let c := fun d : ℝ => (S.toContSeq).c1 (1 / 4) d * countN2 S.L RW
  let L : ℝ := S.L
  let g1 := c δ * L * By * Bx
  let g2a := c (δ / 2) * L ^ 2 * Bx * (c δ * L * By * Bx)
  let g2b := c (δ / 2) * L * Bx * (c δ * L * By * Bx)
  let g3a := c δ * L ^ 2 * Bx * By
  let g3b := c δ * L * Bx * By
  let g23 := (g2a + 4 * g2b + g2b) + (g3a + 4 * g3b)
  let g4 := c (δ / 16) * L * Bx * (c (δ / 8) * Bx * (c (δ / 4) * L * Bx * g23))
  g1 + (g23 + g4)

/-- **The operator of the grouped family**: `𝓜λ + g₂₃ - 𝒞P𝒮g₂₃`. -/
def vwgOp (Λ : F1 →L[ℂ] F0) (Mo No : F0 →L[ℂ] E3) (X0 : F0 →L[ℂ] F0) (Xm : Fin 4 → F0 →L[ℂ] F0)
    (A0 : F1 →L[ℂ] F0) (Am : Fin 4 → F1 →L[ℂ] F0) (T2 : F0 →L[ℂ] E3) (T3 : Fin 4 → F0 →L[ℂ] E3) (T4 : E3 →L[ℂ] E3)
    (Po : F0 →L[ℂ] F0) (Co : F0 →L[ℂ] E3) (Sd : E3 →L[ℂ] F0) : F1 →L[ℂ] E3 :=
  let lam' := (ContinuousLinearMap.id ℂ F0).comp Λ
  let g2 := (T2.comp (X0.comp Λ) + ((T3 0).comp ((Xm 0).comp Λ) + ((T3 1).comp ((Xm 1).comp Λ) +
    ((T3 2).comp ((Xm 2).comp Λ) + (T3 3).comp ((Xm 3).comp Λ))))) + T4.comp (No.comp lam')
  let g3 := T2.comp A0 + ((T3 0).comp (Am 0) + ((T3 1).comp (Am 1) + ((T3 2).comp (Am 2) + (T3 3).comp (Am 3))))
  Mo.comp lam' + ((g2 + g3) + (-ContinuousLinearMap.id ℂ E3).comp (Co.comp (Po.comp (Sd.comp (g2 + g3)))))


/-- The indices of the second and third groups of `lem:vertex-walks`(ii): `(ω, □, ι)` and `(ω, □)`. -/
abbrev vwg23I {IΛ IQ IT : Type} (ωΛ : IΛ → RWalk hD RW) (ωQ : IQ → RWalk hD RW) (ωT : IT → RWalk hD RW) : Type :=
  ProdIdx ωT (prodW ωQ ωΛ) ⊕ ProdIdx ωT ωQ

/-- The walks of the second and third groups. -/
abbrev vwg23W {IΛ IQ IT : Type} (ωΛ : IΛ → RWalk hD RW) (ωQ : IQ → RWalk hD RW) (ωT : IT → RWalk hD RW) :
    vwg23I ωΛ ωQ ωT → RWalk hD RW :=
  Sum.elim (prodW ωT (prodW ωQ ωΛ)) (prodW ωT ωQ)

/-- **The indices of the grouped family of `lem:vertex-walks`(ii)**: `𝓜_□λ`, the second and third groups, and
`-𝒞P𝒮` after them. -/
abbrev vwgI {IΛ IQ IT IP : Type} (ωΛ : IΛ → RWalk hD RW) (ωQ : IQ → RWalk hD RW) (ωT : IT → RWalk hD RW)
    (ωP : IP → RWalk hD RW) : Type :=
  ProdIdx ωQ ωΛ ⊕ (vwg23I ωΛ ωQ ωT ⊕ ProdIdx ωQ (prodW ωP (prodW ωQ (vwg23W ωΛ ωQ ωT))))

/-- **The walks of the grouped family.** -/
abbrev vwgW {IΛ IQ IT IP : Type} (ωΛ : IΛ → RWalk hD RW) (ωQ : IQ → RWalk hD RW) (ωT : IT → RWalk hD RW)
    (ωP : IP → RWalk hD RW) : vwgI ωΛ ωQ ωT ωP → RWalk hD RW :=
  Sum.elim (prodW ωQ ωΛ) (Sum.elim (vwg23W ωΛ ωQ ωT) (prodW ωQ (prodW ωP (prodW ωQ (vwg23W ωΛ ωQ ωT)))))

/-- The terms of the second group: `W_{ω,0}X⁰_□λ_ι + Σ_μ W_{ω,μ}X^μ_□λ_ι + W_{ω,Δ}N_□λ_ι`. -/
abbrev vwg2K {IΛ IQ IT : Type} {ωΛ : IΛ → RWalk hD RW} {ωQ : IQ → RWalk hD RW} {ωT : IT → RWalk hD RW}
    (KΛ : IΛ → Quad S N → F1 →L[ℂ] F0) (KN : IQ → Quad S N → F0 →L[ℂ] E3) (KX0 : IQ → Quad S N → F0 →L[ℂ] F0)
    (KXm : Fin 4 → IQ → Quad S N → F0 →L[ℂ] F0) (K2 : IT → Quad S N → F0 →L[ℂ] E3)
    (K3 : Fin 4 → IT → Quad S N → F0 →L[ℂ] E3) (K4 : IT → Quad S N → E3 →L[ℂ] E3) :
    ProdIdx ωT (prodW ωQ ωΛ) → Quad S N → F1 →L[ℂ] E3 :=
  fun x Φ => ((K2 x.1.1 Φ).comp ((KX0 x.1.2.1.1 Φ).comp (KΛ x.1.2.1.2 Φ)) +
    ((K3 0 x.1.1 Φ).comp ((KXm 0 x.1.2.1.1 Φ).comp (KΛ x.1.2.1.2 Φ)) +
      ((K3 1 x.1.1 Φ).comp ((KXm 1 x.1.2.1.1 Φ).comp (KΛ x.1.2.1.2 Φ)) +
        ((K3 2 x.1.1 Φ).comp ((KXm 2 x.1.2.1.1 Φ).comp (KΛ x.1.2.1.2 Φ)) +
          (K3 3 x.1.1 Φ).comp ((KXm 3 x.1.2.1.1 Φ).comp (KΛ x.1.2.1.2 Φ)))))) +
    (K4 x.1.1 Φ).comp ((KN x.1.2.1.1 Φ).comp ((ContinuousLinearMap.id ℂ F0).comp (KΛ x.1.2.1.2 Φ)))

/-- The terms of the third group: `W_{ω,0}A⁰_□ + Σ_μ W_{ω,μ}A^μ_□`. -/
abbrev vwg3K {IQ IT : Type} {ωQ : IQ → RWalk hD RW} {ωT : IT → RWalk hD RW}
    (KA0 : IQ → Quad S N → F1 →L[ℂ] F0) (KAm : Fin 4 → IQ → Quad S N → F1 →L[ℂ] F0)
    (K2 : IT → Quad S N → F0 →L[ℂ] E3) (K3 : Fin 4 → IT → Quad S N → F0 →L[ℂ] E3) :
    ProdIdx ωT ωQ → Quad S N → F1 →L[ℂ] E3 :=
  fun x Φ => (K2 x.1.1 Φ).comp (KA0 x.1.2 Φ) + ((K3 0 x.1.1 Φ).comp (KAm 0 x.1.2 Φ) +
    ((K3 1 x.1.1 Φ).comp (KAm 1 x.1.2 Φ) + ((K3 2 x.1.1 Φ).comp (KAm 2 x.1.2 Φ) +
      (K3 3 x.1.1 Φ).comp (KAm 3 x.1.2 Φ))))

/-- The terms of the second and third groups. -/
abbrev vwg23K {IΛ IQ IT : Type} {ωΛ : IΛ → RWalk hD RW} {ωQ : IQ → RWalk hD RW} {ωT : IT → RWalk hD RW}
    (KΛ : IΛ → Quad S N → F1 →L[ℂ] F0) (KN : IQ → Quad S N → F0 →L[ℂ] E3) (KX0 : IQ → Quad S N → F0 →L[ℂ] F0)
    (KXm : Fin 4 → IQ → Quad S N → F0 →L[ℂ] F0) (KA0 : IQ → Quad S N → F1 →L[ℂ] F0)
    (KAm : Fin 4 → IQ → Quad S N → F1 →L[ℂ] F0) (K2 : IT → Quad S N → F0 →L[ℂ] E3)
    (K3 : Fin 4 → IT → Quad S N → F0 →L[ℂ] E3) (K4 : IT → Quad S N → E3 →L[ℂ] E3) :
    vwg23I ωΛ ωQ ωT → Quad S N → F1 →L[ℂ] E3 :=
  Sum.elim (vwg2K (ωΛ := ωΛ) (ωQ := ωQ) (ωT := ωT) KΛ KN KX0 KXm K2 K3 K4)
    (vwg3K (ωQ := ωQ) (ωT := ωT) KA0 KAm K2 K3)

/-- **The terms of the grouped family**: `𝓜_□λ_ι`, the second and third groups, and `-𝒞_□P_ι𝒮_□` after them. -/
abbrev vwgK {IΛ IQ IT IP : Type} {ωΛ : IΛ → RWalk hD RW} {ωQ : IQ → RWalk hD RW} {ωT : IT → RWalk hD RW}
    {ωP : IP → RWalk hD RW} (KΛ : IΛ → Quad S N → F1 →L[ℂ] F0) (KM KN : IQ → Quad S N → F0 →L[ℂ] E3)
    (KX0 : IQ → Quad S N → F0 →L[ℂ] F0) (KXm : Fin 4 → IQ → Quad S N → F0 →L[ℂ] F0)
    (KA0 : IQ → Quad S N → F1 →L[ℂ] F0) (KAm : Fin 4 → IQ → Quad S N → F1 →L[ℂ] F0)
    (KC : IQ → Quad S N → F0 →L[ℂ] E3) (KS : IQ → Quad S N → E3 →L[ℂ] F0) (K2 : IT → Quad S N → F0 →L[ℂ] E3)
    (K3 : Fin 4 → IT → Quad S N → F0 →L[ℂ] E3) (K4 : IT → Quad S N → E3 →L[ℂ] E3)
    (KP : IP → Quad S N → F0 →L[ℂ] F0) : vwgI ωΛ ωQ ωT ωP → Quad S N → F1 →L[ℂ] E3 :=
  Sum.elim (fun x Φ => (KM x.1.1 Φ).comp ((ContinuousLinearMap.id ℂ F0).comp (KΛ x.1.2 Φ)))
    (Sum.elim (vwg23K (ωΛ := ωΛ) (ωQ := ωQ) (ωT := ωT) KΛ KN KX0 KXm KA0 KAm K2 K3 K4)
      (fun x Φ => (-ContinuousLinearMap.id ℂ E3).comp ((KC x.1.1 Φ).comp ((KP x.1.2.1.1 Φ).comp
        ((KS x.1.2.1.2.1.1 Φ).comp (vwg23K (ωΛ := ωΛ) (ωQ := ωQ) (ωT := ωT) KΛ KN KX0 KXm KA0 KAm K2 K3 K4
          x.1.2.1.2.1.2 Φ))))))

/-- **The grouped family of `lem:vertex-walks`(ii)** from the families of the factors with explicit index sets, its
expansions, and the dependence of the `1`-forms of its terms on the quadruple. -/
theorem vw_ii_grouped (β : ℝ) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ : ℝ} (hδ : 0 < δ)
    (hr : ∀ k : ℕ, k ≤ 4 → (S.toContSeq).r1 (1 / 4) (δ / 2 ^ k) ≤ RM ∧ 8 * Real.log S.L ≤ δ / 2 ^ k * RM)
    {P : Quad S N → Prop} (hP : ∀ Φ, P Φ → Admissible hD RW 𝔔 Set.univ Φ) {Bx By : ℝ}
    {Rel : Quad S N → Quad S N → Prop} (hRelU : ∀ Φ Φ₂, Rel Φ Φ₂ → Φ.U = Φ₂.U)
    {IΛ IQ IT IP : Type} {ωΛ : IΛ → RWalk hD RW} {ωQ : IQ → RWalk hD RW} {ωT : IT → RWalk hD RW}
    {ωP : IP → RWalk hD RW} {bΛ : IΛ → ℝ} {KΛ : IΛ → Quad S N → F1 →L[ℂ] F0}
    {bM bN bX0 bA0 bC bS : IQ → ℝ} {bXm bAm : Fin 4 → IQ → ℝ}
    {KM KN : IQ → Quad S N → F0 →L[ℂ] E3} {KX0 : IQ → Quad S N → F0 →L[ℂ] F0}
    {KXm : Fin 4 → IQ → Quad S N → F0 →L[ℂ] F0} {KA0 : IQ → Quad S N → F1 →L[ℂ] F0}
    {KAm : Fin 4 → IQ → Quad S N → F1 →L[ℂ] F0} {KC : IQ → Quad S N → F0 →L[ℂ] E3}
    {KS : IQ → Quad S N → E3 →L[ℂ] F0} {b2 b4 : IT → ℝ} {b3 : Fin 4 → IT → ℝ}
    {K2 : IT → Quad S N → F0 →L[ℂ] E3} {K3 : Fin 4 → IT → Quad S N → F0 →L[ℂ] E3}
    {K4 : IT → Quad S N → E3 →L[ℂ] E3} {bP : IP → ℝ} {KP : IP → Quad S N → F0 →L[ℂ] F0}
    (hΛ : IsWalkFamily G (fieldKind1 β) (fieldLapKind β) 𝔔 Bx 1 δ ωΛ bΛ KΛ)
    (hM : IsWalkFamily G (fieldKind β) (divKind β) 𝔔 By (-2) δ ωQ bM KM)
    (hN : IsWalkFamily G (fieldKind β) (divKind β) 𝔔 By (-2) δ ωQ bN KN)
    (hX0 : IsWalkFamily G (fieldLapKind β) sourceKind 𝔔 By (-3) δ ωQ bX0 KX0)
    (hXm : ∀ μ, IsWalkFamily G (fieldLapKind β) sourceKind 𝔔 By (-2) δ ωQ (bXm μ) (KXm μ))
    (hA0 : IsWalkFamily G (fieldKind1 β) sourceKind 𝔔 By (-2) δ ωQ bA0 KA0)
    (hAm : ∀ μ, IsWalkFamily G (fieldKind1 β) sourceKind 𝔔 By (-1) δ ωQ (bAm μ) (KAm μ))
    (hC : IsWalkFamily G (fieldKind β) (divKind β) 𝔔 Bx 0 δ ωQ bC KC)
    (hS : IsWalkFamily G (divKind β) sourceKind 𝔔 Bx 1 δ ωQ bS KS)
    (hT2 : IsWalkFamily G sourceKind (divKind β) 𝔔 Bx 1 δ ωT b2 K2)
    (hT3 : ∀ μ, IsWalkFamily G sourceKind (divKind β) 𝔔 Bx 0 δ ωT (b3 μ) (K3 μ))
    (hT4 : IsWalkFamily G (divKind β) (divKind β) 𝔔 Bx 0 δ ωT b4 K4)
    (hPf : IsWalkFamily G sourceKind (fieldKind β) 𝔔 Bx (-1) δ ωP bP KP)
    (hmid2 : ∀ j Φ f, IsMid (K2 j Φ f)) (hmid3 : ∀ μ j Φ f, IsMid (K3 μ j Φ f))
    (hmid4 : ∀ j Φ f, IsMid (K4 j Φ f))
    {Λo : Quad S N → F1 →L[ℂ] F0} {Mo No : Quad S N → F0 →L[ℂ] E3} {X0o : Quad S N → F0 →L[ℂ] F0}
    {Xmo : Fin 4 → Quad S N → F0 →L[ℂ] F0} {A0o : Quad S N → F1 →L[ℂ] F0} {Amo : Fin 4 → Quad S N → F1 →L[ℂ] F0}
    {T2o : Quad S N → F0 →L[ℂ] E3} {T3o : Fin 4 → Quad S N → F0 →L[ℂ] E3} {T4o : Quad S N → E3 →L[ℂ] E3}
    {Po : Quad S N → F0 →L[ℂ] F0} {Co : Quad S N → F0 →L[ℂ] E3} {So : Quad S N → E3 →L[ℂ] F0}
    (eΛ : ∀ Φ, P Φ → IsWalkExpansion KΛ Φ (Λo Φ)) (eM : ∀ Φ, P Φ → IsWalkExpansion KM Φ (Mo Φ))
    (eN : ∀ Φ, P Φ → IsWalkExpansion KN Φ (No Φ)) (eX0 : ∀ Φ, P Φ → IsWalkExpansion KX0 Φ (X0o Φ))
    (eXm : ∀ μ Φ, P Φ → IsWalkExpansion (KXm μ) Φ (Xmo μ Φ)) (eA0 : ∀ Φ, P Φ → IsWalkExpansion KA0 Φ (A0o Φ))
    (eAm : ∀ μ Φ, P Φ → IsWalkExpansion (KAm μ) Φ (Amo μ Φ)) (eT2 : ∀ Φ, P Φ → IsWalkExpansion K2 Φ (T2o Φ))
    (eT3 : ∀ μ Φ, P Φ → IsWalkExpansion (K3 μ) Φ (T3o μ Φ)) (eT4 : ∀ Φ, P Φ → IsWalkExpansion K4 Φ (T4o Φ))
    (eP : ∀ Φ, P Φ → IsWalkExpansion KP Φ (Po Φ)) (eC : ∀ Φ, P Φ → IsWalkExpansion KC Φ (Co Φ))
    (eS : ∀ Φ, P Φ → IsWalkExpansion KS Φ (So Φ))
    (hΛU : ∀ ι Φ Φ₂, Φ.U = Φ₂.U → KΛ ι Φ = KΛ ι Φ₂) (hPU : ∀ ι Φ Φ₂, Φ.U = Φ₂.U → KP ι Φ = KP ι Φ₂)
    (hCU : ∀ q Φ Φ₂, Φ.U = Φ₂.U → KC q Φ = KC q Φ₂) (hSU : ∀ q Φ Φ₂, Φ.U = Φ₂.U → KS q Φ = KS q Φ₂)
    (hMJ : ∀ q Φ Φ₂, Rel Φ Φ₂ → ∀ l, fSource Φ.U (KM q Φ l) = fSource Φ.U (KM q Φ₂ l))
    (hthL : ∀ j q Φ Φ₂, Rel Φ Φ₂ → ∀ l : F0,
      K2 j Φ (KX0 q Φ l) + (K3 0 j Φ (KXm 0 q Φ l) + (K3 1 j Φ (KXm 1 q Φ l) + (K3 2 j Φ (KXm 2 q Φ l) +
        K3 3 j Φ (KXm 3 q Φ l)))) + K4 j Φ (KN q Φ l) =
      K2 j Φ₂ (KX0 q Φ₂ l) + (K3 0 j Φ₂ (KXm 0 q Φ₂ l) + (K3 1 j Φ₂ (KXm 1 q Φ₂ l) + (K3 2 j Φ₂ (KXm 2 q Φ₂ l) +
        K3 3 j Φ₂ (KXm 3 q Φ₂ l)))) + K4 j Φ₂ (KN q Φ₂ l))
    (hthA : ∀ j q Φ Φ₂, Rel Φ Φ₂ → ∀ A : F1,
      K2 j Φ (KA0 q Φ A) + (K3 0 j Φ (KAm 0 q Φ A) + (K3 1 j Φ (KAm 1 q Φ A) + (K3 2 j Φ (KAm 2 q Φ A) +
        K3 3 j Φ (KAm 3 q Φ A)))) =
      K2 j Φ₂ (KA0 q Φ₂ A) + (K3 0 j Φ₂ (KAm 0 q Φ₂ A) + (K3 1 j Φ₂ (KAm 1 q Φ₂ A) + (K3 2 j Φ₂ (KAm 2 q Φ₂ A) +
        K3 3 j Φ₂ (KAm 3 q Φ₂ A))))) :
    ∃ b : vwgI ωΛ ωQ ωT ωP → ℝ,
      IsWalkFamily G (fieldKind1 β) (divKind β) 𝔔 (vwgC S RW δ Bx By) (-1) (δ / 32) (vwgW ωΛ ωQ ωT ωP) b
        (vwgK (ωΛ := ωΛ) (ωQ := ωQ) (ωT := ωT) (ωP := ωP) KΛ KM KN KX0 KXm KA0 KAm KC KS K2 K3 K4 KP) ∧
      (∀ Φ, P Φ → IsWalkExpansion
        (vwgK (ωΛ := ωΛ) (ωQ := ωQ) (ωT := ωT) (ωP := ωP) KΛ KM KN KX0 KXm KA0 KAm KC KS K2 K3 K4 KP) Φ (vwgOp (Λo Φ) (Mo Φ) (No Φ) (X0o Φ) (fun μ => Xmo μ Φ) (A0o Φ)
        (fun μ => Amo μ Φ) (T2o Φ) (fun μ => T3o μ Φ) (T4o Φ) (Po Φ) (Co Φ) (So Φ))) ∧
      ∀ ι Φ Φ₂, Rel Φ Φ₂ → ∀ A, fSource Φ.U ((vwgK (ωΛ := ωΛ) (ωQ := ωQ) (ωT := ωT) (ωP := ωP) KΛ KM KN KX0 KXm KA0 KAm KC KS K2 K3 K4 KP) ι Φ A) =
        fSource Φ.U ((vwgK (ωΛ := ωΛ) (ωQ := ωQ) (ωT := ωT) (ωP := ωP) KΛ KM KN KX0 KXm KA0 KAm KC KS K2 K3 K4 KP) ι Φ₂ A) := by
  have sk := sourceKind_isBlockNorm (N := N) (S := S)
  have fk := fieldKind_isBlockNorm (N := N) (S := S) β
  have fk1 := fieldKind1_isBlockNorm (N := N) (S := S) β
  have flk := fieldLapKind_isBlockNorm (N := N) (S := S) β
  have dk := divKind_isBlockNorm (N := N) (S := S) β
  obtain ⟨r0, l0⟩ := hr 0 (by norm_num)
  obtain ⟨r1, l1⟩ := hr 1 (by norm_num)
  obtain ⟨r2, l2⟩ := hr 2 (by norm_num)
  obtain ⟨r3, l3⟩ := hr 3 (by norm_num)
  obtain ⟨r4, l4⟩ := hr 4 (by norm_num)
  rw [pow_zero, div_one] at r0 l0
  rw [pow_one] at r1 l1
  rw [show (2 : ℝ) ^ 2 = 4 by norm_num] at r2 l2
  rw [show (2 : ℝ) ^ 3 = 8 by norm_num] at r3 l3
  rw [show (2 : ℝ) ^ 4 = 16 by norm_num] at r4 l4
  have hδ2 : 0 < δ / 2 := by positivity
  have hδ4 : 0 < δ / 4 := by positivity
  have hδ8 : 0 < δ / 8 := by positivity
  have hδ16 : 0 < δ / 16 := by positivity
  have hsubF : ∀ {I : Type} {ω : I → RWalk hD RW} {K₁ K₂ : I → Quad S N → F1 →L[ℂ] E3},
      (∀ ι Φ f, IsMid (K₁ ι Φ f)) → (∀ ι Φ f, IsMid (K₂ ι Φ f)) → ∀ ι Φ,
      Admissible hD RW 𝔔 (ω ι).X Φ → ∀ f y, (divKind β).blk Φ.U (K₁ ι Φ f + K₂ ι Φ f) y ≤
        (divKind β).blk Φ.U (K₁ ι Φ f) y + (divKind β).blk Φ.U (K₂ ι Φ f) y :=
    fun h1 h2 ι Φ _ f y => divKind_mid_add_le β Φ.U (h1 ι Φ f) (h2 ι Φ f) y
  -- the field of `λ` read as a field
  have hΛf := hΛ.comp_left (ContinuousLinearMap.id ℂ F0) zero_le_one
    (fun U g y => by rw [one_mul]; exact lapField_le U β g y) fk.nonneg (fun u _ g => rfl)
  -- (2) the summands of the index `(ω, □, ι)`
  have ia := (prod_family hsep hX0 hΛ fk1 flk hδ r0 (hp_le (by norm_num) l0)).congr_params rfl
    (show (-3 : ℤ) + 1 = -2 by norm_num) rfl
  have ib := fun μ => (prod_family hsep (hXm μ) hΛ fk1 flk hδ r0 (hp_le (by norm_num) l0)).congr_params rfl
    (show (-2 : ℤ) + 1 = -1 by norm_num) rfl
  have ic := (prod_family hsep hN hΛf fk1 fk hδ r0 (hp_le (by norm_num) l0)).congr_params rfl
    (show (-2 : ℤ) + 1 = -1 by norm_num) rfl
  have T2h := hT2.mono_rate sk.nonneg (half_le_self hδ.le)
  have T3h := fun μ => (hT3 μ).mono_rate sk.nonneg (half_le_self hδ.le)
  have T4h := hT4.mono_rate dk.nonneg (half_le_self hδ.le)
  have oa := (prod_family hsep T2h ia fk1 sk hδ2 r1 (hp_le (by norm_num) l1)).congr_params rfl
    (show (1 : ℤ) + -2 = -1 by norm_num) (show δ / 2 / 2 = δ / 4 by ring)
  have ob := fun μ => (prod_family hsep (T3h μ) (ib μ) fk1 sk hδ2 r1 (hp_le (by norm_num) l1)).congr_params rfl
    (show (0 : ℤ) + -1 = -1 by norm_num) (show δ / 2 / 2 = δ / 4 by ring)
  have oc := (prod_family hsep T4h ic fk1 dk hδ2 r1 (hp_le (by norm_num) l1)).congr_params rfl
    (show (0 : ℤ) + -1 = -1 by norm_num) (show δ / 2 / 2 = δ / 4 by ring)
  have g2b := (ob 0).add_same ((ob 1).add_same ((ob 2).add_same (ob 3) dk.nonneg
      (hsubF (fun _ _ _ => hmid3 _ _ _ _) (fun _ _ _ => hmid3 _ _ _ _)) (divKind_act_add β)) dk.nonneg
      (hsubF (fun _ _ _ => hmid3 _ _ _ _) (fun _ _ _ => (hmid3 _ _ _ _).add (hmid3 _ _ _ _)))
      (divKind_act_add β)) dk.nonneg
    (hsubF (fun _ _ _ => hmid3 _ _ _ _)
      (fun _ _ _ => (hmid3 _ _ _ _).add ((hmid3 _ _ _ _).add (hmid3 _ _ _ _)))) (divKind_act_add β)
  have g2a := oa.add_same g2b dk.nonneg
    (hsubF (fun _ _ _ => hmid2 _ _ _)
      (fun _ _ _ => (hmid3 _ _ _ _).add ((hmid3 _ _ _ _).add ((hmid3 _ _ _ _).add (hmid3 _ _ _ _)))))
    (divKind_act_add β)
  have g2 := g2a.add_same oc dk.nonneg
    (hsubF (fun _ _ _ => (hmid2 _ _ _).add
      ((hmid3 _ _ _ _).add ((hmid3 _ _ _ _).add ((hmid3 _ _ _ _).add (hmid3 _ _ _ _)))))
      (fun _ _ _ => hmid4 _ _ _)) (divKind_act_add β)
  -- (3) the summands of the index `(ω, □)`
  have pa := ((prod_family hsep hT2 hA0 fk1 sk hδ r0 (hp_le (by norm_num) l0)).congr_params rfl
    (show (1 : ℤ) + -2 = -1 by norm_num) rfl).mono_rate fk1.nonneg (by linarith : δ / 4 ≤ δ / 2)
  have pb := fun μ => ((prod_family hsep (hT3 μ) (hAm μ) fk1 sk hδ r0 (hp_le (by norm_num) l0)).congr_params rfl
    (show (0 : ℤ) + -1 = -1 by norm_num) rfl).mono_rate fk1.nonneg (by linarith : δ / 4 ≤ δ / 2)
  have g3b := (pb 0).add_same ((pb 1).add_same ((pb 2).add_same (pb 3) dk.nonneg
      (hsubF (fun _ _ _ => hmid3 _ _ _ _) (fun _ _ _ => hmid3 _ _ _ _)) (divKind_act_add β)) dk.nonneg
      (hsubF (fun _ _ _ => hmid3 _ _ _ _) (fun _ _ _ => (hmid3 _ _ _ _).add (hmid3 _ _ _ _)))
      (divKind_act_add β)) dk.nonneg
    (hsubF (fun _ _ _ => hmid3 _ _ _ _)
      (fun _ _ _ => (hmid3 _ _ _ _).add ((hmid3 _ _ _ _).add (hmid3 _ _ _ _)))) (divKind_act_add β)
  have g3 := pa.add_same g3b dk.nonneg
    (hsubF (fun _ _ _ => hmid2 _ _ _)
      (fun _ _ _ => (hmid3 _ _ _ _).add ((hmid3 _ _ _ _).add ((hmid3 _ _ _ _).add (hmid3 _ _ _ _)))))
    (divKind_act_add β)
  have g23 := g2.sum g3
  -- (4) `-𝒞P𝒮` after the second and third groups
  have s4 := (prod_family hsep (hS.mono_rate dk.nonneg (by linarith : δ / 4 ≤ δ)) g23 fk1 dk hδ4 r2
    (hp_le (by norm_num) l2)).congr_params rfl (show (1 : ℤ) + -1 = 0 by norm_num) (show δ / 4 / 2 = δ / 8 by ring)
  have p4 := (prod_family hsep (hPf.mono_rate sk.nonneg (by linarith : δ / 8 ≤ δ)) s4 fk1 sk hδ8 r3
    (hp_le (by norm_num) l3)).congr_params rfl (show (-1 : ℤ) + 0 = -1 by norm_num)
    (show δ / 8 / 2 = δ / 16 by ring)
  have c4 := (prod_family hsep (hC.mono_rate fk.nonneg (by linarith : δ / 16 ≤ δ)) p4 fk1 fk hδ16 r4
    (hp_le (by norm_num) l4)).congr_params rfl (show (0 : ℤ) + -1 = -1 by norm_num)
    (show δ / 16 / 2 = δ / 32 by ring)
  have g4 := c4.comp_left (-ContinuousLinearMap.id ℂ E3) zero_le_one
    (fun U g y => by
      rw [show (-ContinuousLinearMap.id ℂ E3) g = (-1 : ℂ) • g by simp, dk.smul]; simp)
    dk.nonneg (fun u _ g => by
      rw [show ∀ s : E3, (-ContinuousLinearMap.id ℂ E3) s = (-1 : ℂ) • s from fun s => by simp,
        show ∀ s : E3, (-ContinuousLinearMap.id ℂ E3) s = (-1 : ℂ) • s from fun s => by simp,
        divKind_act_smul])
  -- (1) `𝓜_□λ`
  have f1 := ((prod_family hsep hM hΛf fk1 fk hδ r0 (hp_le (by norm_num) l0)).congr_params rfl
    (show (-2 : ℤ) + 1 = -1 by norm_num) rfl).mono_rate fk1.nonneg (by linarith : δ / 32 ≤ δ / 2)
  have tot := f1.sum ((g23.mono_rate fk1.nonneg (by linarith : δ / 32 ≤ δ / 4)).sum g4)
  refine ⟨_, tot.congr_params ?_ rfl rfl, fun Φ hΦP => ?_, ?_⟩
  · simp only [vwgC, Int.natAbs_one, Int.natAbs_neg, Int.natAbs_zero, pow_one, pow_zero]
    norm_num
    ring
  · have hΦ := hP Φ hΦP
    have eΛf := (eΛ Φ hΦP).comp_left (ContinuousLinearMap.id ℂ F0)
    have eia := prod_expansion hsep hX0 hΛ fk1 flk sk hδ r0 (hp_le (by norm_num) l0) Φ _ _ hΦ (eX0 Φ hΦP) (eΛ Φ hΦP)
    have eib := fun μ => prod_expansion hsep (hXm μ) hΛ fk1 flk sk hδ r0 (hp_le (by norm_num) l0) Φ _ _ hΦ
      (eXm μ Φ hΦP) (eΛ Φ hΦP)
    have eic := prod_expansion hsep hN hΛf fk1 fk dk hδ r0 (hp_le (by norm_num) l0) Φ _ _ hΦ (eN Φ hΦP) eΛf
    have eoa := prod_expansion hsep T2h ia fk1 sk dk hδ2 r1 (hp_le (by norm_num) l1) Φ _ _ hΦ (eT2 Φ hΦP) eia
    have eob := fun μ => prod_expansion hsep (T3h μ) (ib μ) fk1 sk dk hδ2 r1 (hp_le (by norm_num) l1) Φ _ _ hΦ
      (eT3 μ Φ hΦP) (eib μ)
    have eoc := prod_expansion hsep T4h ic fk1 dk dk hδ2 r1 (hp_le (by norm_num) l1) Φ _ _ hΦ (eT4 Φ hΦP) eic
    have eg2 := (eoa.add_same ((eob 0).add_same ((eob 1).add_same ((eob 2).add_same (eob 3))))).add_same eoc
    have epa := prod_expansion hsep hT2 hA0 fk1 sk dk hδ r0 (hp_le (by norm_num) l0) Φ _ _ hΦ (eT2 Φ hΦP)
      (eA0 Φ hΦP)
    have epb := fun μ => prod_expansion hsep (hT3 μ) (hAm μ) fk1 sk dk hδ r0 (hp_le (by norm_num) l0) Φ _ _ hΦ
      (eT3 μ Φ hΦP) (eAm μ Φ hΦP)
    have eg3 := epa.add_same ((epb 0).add_same ((epb 1).add_same ((epb 2).add_same (epb 3))))
    have eg23 := eg2.sum eg3
    have es4 := prod_expansion hsep (hS.mono_rate dk.nonneg (by linarith : δ / 4 ≤ δ)) g23 fk1 dk sk hδ4 r2
      (hp_le (by norm_num) l2) Φ _ _ hΦ (eS Φ hΦP) eg23
    have ep4 := prod_expansion hsep (hPf.mono_rate sk.nonneg (by linarith : δ / 8 ≤ δ)) s4 fk1 sk fk hδ8 r3
      (hp_le (by norm_num) l3) Φ _ _ hΦ (eP Φ hΦP) es4
    have ec4 := prod_expansion hsep (hC.mono_rate fk.nonneg (by linarith : δ / 16 ≤ δ)) p4 fk1 fk dk hδ16 r4
      (hp_le (by norm_num) l4) Φ _ _ hΦ (eC Φ hΦP) ep4
    have eg4 := ec4.comp_left (-ContinuousLinearMap.id ℂ E3)
    have ef1 := prod_expansion hsep hM hΛf fk1 fk dk hδ r0 (hp_le (by norm_num) l0) Φ _ _ hΦ (eM Φ hΦP) eΛf
    exact ef1.sum (eg23.sum eg4)
  · intro ι Φ Φ₂ hRl A
    have hU := hRelU Φ Φ₂ hRl
    have hl : ∀ ι₁, KΛ ι₁ Φ₂ = KΛ ι₁ Φ := fun ι₁ => (hΛU ι₁ Φ Φ₂ hU).symm
    rcases ι with x | (y | y) | z
    · simp only [Sum.elim_inl, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hl]
      exact hMJ _ Φ Φ₂ hRl _
    · simp only [Sum.elim_inr, Sum.elim_inl, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, hl]
      rw [hthL _ _ Φ Φ₂ hRl]
    · simp only [Sum.elim_inr, Sum.elim_inl, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply]
      rw [hthA _ _ Φ Φ₂ hRl]
    · obtain ⟨⟨q, ⟨⟨pi, ⟨⟨q', w⟩, h3⟩⟩, h2⟩⟩, h1⟩ := z
      rcases w with ⟨⟨j, ⟨⟨q₂, ι₂⟩, h5⟩⟩, h4⟩ | ⟨⟨j, q₂⟩, h4⟩
      · simp only [Sum.elim_inr, Sum.elim_inl, ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearMap.add_apply, hCU q Φ Φ₂ hU, hPU pi Φ Φ₂ hU,
          hSU q' Φ Φ₂ hU, hl]
        rw [hthL j q₂ Φ Φ₂ hRl]
      · simp only [Sum.elim_inr, ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearMap.add_apply, hCU q Φ Φ₂ hU, hPU pi Φ Φ₂ hU,
          hSU q' Φ Φ₂ hU]
        rw [hthA j q₂ Φ Φ₂ hRl]

end WalkFamilies
end CoreLean

end
