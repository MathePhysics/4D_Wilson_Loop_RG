module

public import CoreLean.GD10

@[expose] public section

/-! # `lem:g-walks`: the families (G10) and (G11)

BALABAN_CORE.tex, proof of `lem:g-walks`, (G10), (G11) (l. 9982): `T_4`, first part:
`χDG'_ωQ'^* · (1 - χ)𝒞 · Q'G'_{ω'} · 1_{Y^h_□} · 𝒢_□`, and second part: `χDG'_ωQ'^* · χ𝒞(1 - χ) · Q'G'_{ω'} · 1_{Y^h_□} ·
𝒢_□`, "each with `D = M_w/(4L³)` between the points outside `□` of the restriction `1 - χ` and those of `Y^h_□`". The factor
`1_{Y^h_□}` is the family of one cube `ind_family`, which carries the cube; the restrictions are optional sets
`Y₁(□)`, `Y₂(□)` at the junctions before and after `𝒞` and `Y^h(□)` at the junction before `1_{Y^h_□}`, and the family
carries the factor `e^{-δD/4}` for the separation of the junction `i < 3` from that of `Y^h(□)`.
* `chainComp_four_s6`, `s6_family`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge WalkLocal PartitionUnity SmallFieldBlocks
open scoped Classical

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "CL" => (Fine → Mat) →L[ℂ] (Fine → Mat)

omit [NeZero N] in
lemma chainComp_four_s6 (o1 o2 : Option (Set (Bp S))) (Y3 : Set (Bp S)) (K : Fin 4 → CL) :
    chainComp 4 (fun _ => Fine → Mat) (restA (fun _ => restCLM S N) ![none, o1, o2, some Y3, none]) K =
      (K 0).comp ((restA (fun _ => restCLM S N) ![none, o1, o2, some Y3, none] 1).comp ((K 1).comp
        ((restA (fun _ => restCLM S N) ![none, o1, o2, some Y3, none] 2).comp ((K 2).comp
          ((restCLM S N (⋃ y ∈ Y3, (blockOf y : Set Fine))).comp (K 3)))))) := by
  ext f x
  rfl

variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}

/-- The indices of `s6_family`: the diagonal tuples of the factors with `𝒢_□` attached. -/
abbrev s6Idx {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {I0 I1 I2 Q : Type} (ω0 : I0 → RWalk hD RW) (ω1 : I1 → RWalk hD RW) (ω2 : I2 → RWalk hD RW) (ω3 : Q → RWalk hD RW) (ωZ : Q → RWalk hD RW) : Type :=
  PdgIdx (by norm_num) (tup4 ω0 ω1 ω2 ω3) (tup4 (fun _ : I0 => (none : Option Q)) (fun _ : I1 => (none : Option Q)) (fun _ : I2 => (none : Option Q)) (fun x : Q => some x)) 3 (fun x : Q => x) ωZ

/-- **The walks of `s6_family`.** -/
abbrev s6W {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {I0 I1 I2 Q : Type} (ω0 : I0 → RWalk hD RW) (ω1 : I1 → RWalk hD RW) (ω2 : I2 → RWalk hD RW) (ω3 : Q → RWalk hD RW) (ωZ : Q → RWalk hD RW) :
    s6Idx ω0 ω1 ω2 ω3 ωZ → RWalk hD RW :=
  pdgW (by norm_num) (tup4 ω0 ω1 ω2 ω3) (tup4 (fun _ : I0 => (none : Option Q)) (fun _ : I1 => (none : Option Q)) (fun _ : I2 => (none : Option Q)) (fun x : Q => some x)) 3 (fun x : Q => x) ωZ

/-- **The terms of `s6_family`.** -/
abbrev s6K {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {I0 I1 I2 Q : Type} {ω0 : I0 → RWalk hD RW} {ω1 : I1 → RWalk hD RW} {ω2 : I2 → RWalk hD RW} {ω3 : Q → RWalk hD RW} {ωZ : Q → RWalk hD RW} (Y1 : Q → Option (Set (Bp S))) (Y2 : Q → Option (Set (Bp S))) (Y3 : Q → Set (Bp S))
    (K0 : I0 → Quad S N → (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)) (K1 : I1 → Quad S N → (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)) (K2 : I2 → Quad S N → (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)) (K3 : Q → Quad S N → (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ))
    (KZ : Q → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)) :
    s6Idx ω0 ω1 ω2 ω3 ωZ → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ]
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) :=
  pdgK (fun q => ![none, Y1 q, Y2 q, some (Y3 q), none]) (tup4 K0 K1 K2 K3) KZ

/-- **(G10), (G11)**: the diagonal products `A₀ · 1_{Y₁(□)} · C · 1_{Y₂(□)} · A₂ · 1_{Y₃(□)} · K₃(□) · 𝒢_□`, with the
factor `e^{-δD/4}` when the restriction set at the junction `i < 3` and `Y₃(□)` are `D` apart. -/
theorem s6_family (G : GaugeGroup N) (hD : GridDirichlet S hM hR ΩD) (RW : ℕ) (h28 : 28 ≤ S.L)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ Sc : ℝ} (hδ : 0 < δ) (hSc : 0 ≤ Sc)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 4 * Sc * Real.log S.L ≤ δ / 4 * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr2 : (S.toContSeq).r1 (1 / 4) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr4 : (S.toContSeq).r1 (1 / 4) (δ / 4) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) {Q I0 I1 I2 : Type} [Fintype Q]
    {ω0 : I0 → RWalk hD RW} {b0 : I0 → ℝ} {K0 : I0 → Quad S N → CL} {B0 : ℝ} {p0 : ℤ}
    (h0 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 B0 p0 δ ω0 b0 K0)
    {ω1 : I1 → RWalk hD RW} {b1 : I1 → ℝ} {K1 : I1 → Quad S N → CL} {B1 : ℝ} {p1 : ℤ}
    (h1 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 B1 p1 δ ω1 b1 K1)
    {ω2 : I2 → RWalk hD RW} {b2 : I2 → ℝ} {K2 : I2 → Quad S N → CL} {B2 : ℝ} {p2 : ℤ}
    (h2 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 B2 p2 δ ω2 b2 K2)
    {ω3 : Q → RWalk hD RW} {b3 : Q → ℝ} {K3 : Q → Quad S N → CL} {B3 : ℝ} {p3 : ℤ}
    (h3 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 B3 p3 δ ω3 b3 K3)
    {ωZ : Q → RWalk hD RW} {bZ : Q → ℝ} {KZ : Q → Quad S N → Forms →L[ℂ] (Fine → Mat)} {BZ : ℝ} {pZ : ℤ}
    (hZ : IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind 𝔔 BZ pZ δ ωZ bZ KZ)
    (hp : ∀ i : Fin 4, 1 ≤ i.1 →
      |((∑ j ∈ Finset.univ.filter (fun j : Fin 4 => i ≤ j), ![p0, p1, p2, p3] j : ℤ) : ℝ)| ≤ Sc)
    (hpZ : |((pZ : ℤ) : ℝ)| ≤ Sc) (Y1 Y2 : Q → Option (Set (Bp S))) (Y3 : Q → Set (Bp S))
    (i : Fin 5) (hi : i < 3) {D : ℝ} (hD0 : 0 ≤ D)
    (hYD : ∀ q (y y' : Bp S), inOpt (![none, Y1 q, Y2 q, some (Y3 q), none] i) y → y' ∈ Y3 q →
      D ≤ S.dF y.1 y'.1) :
    (∃ b' : s6Idx ω0 ω1 ω2 ω3 ωZ → ℝ,
        IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind 𝔔
          ((S.toContSeq).c1 (1 / 4) (δ / 4) * (S.L : ℝ) ^ Sc * countN2 S.L RW *
            (Real.exp (-(δ * D / 4)) * (((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc * countN2 S.L RW) ^ 3 *
              (B0 * B1 * B2 * B3)) * BZ))
          (p0 + p1 + p2 + p3 + pZ) (δ / 4 / 2)
          (s6W ω0 ω1 ω2 ω3 ωZ) b' (s6K Y1 Y2 Y3 K0 K1 K2 K3 KZ)) ∧
      ∀ (Φ : Quad S N) (A0 A1 A2 : CL), Admissible hD RW 𝔔 Set.univ Φ →
        IsWalkExpansion K0 Φ A0 → IsWalkExpansion K1 Φ A1 → IsWalkExpansion K2 Φ A2 →
        IsWalkExpansion (s6K (ω0 := ω0) (ω1 := ω1) (ω2 := ω2) (ω3 := ω3) (ωZ := ωZ) Y1 Y2 Y3 K0 K1 K2 K3 KZ) Φ (∑ q, (A0.comp
          ((restA (fun _ => restCLM S N) ![none, Y1 q, Y2 q, some (Y3 q), none] 1).comp (A1.comp
            ((restA (fun _ => restCLM S N) ![none, Y1 q, Y2 q, some (Y3 q), none] 2).comp (A2.comp
              ((restCLM S N (⋃ y ∈ Y3 q, (blockOf y : Set Fine))).comp (K3 q Φ))))))).comp (KZ q Φ)) := by
  let I : Fin 4 → Type := ![I0, I1, I2, Q]
  let ω : (i : Fin 4) → I i → RWalk hD RW := tup4 ω0 ω1 ω2 ω3
  let b : (i : Fin 4) → I i → ℝ := fun i => match i with
    | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3
  let K : (i : Fin 4) → I i → Quad S N → CL := tup4 K0 K1 K2 K3
  let loc : (i : Fin 4) → I i → Option Q := tup4 (fun _ : I0 => (none : Option Q)) (fun _ : I1 => (none : Option Q)) (fun _ : I2 => (none : Option Q)) (fun x : Q => some x)
  have hfam : ∀ i : Fin 4, IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 (![B0, B1, B2, B3] i)
      (![p0, p1, p2, p3] i) δ (ω i) (b i) (K i) := by
    intro i
    fin_cases i
    exacts [h0, h1, h2, h3]
  obtain ⟨-, hSep, hE⟩ := prod_diag_G G hD RW h28 hsep 4 (by norm_num) hδ hSc hr1 hlog hr2 hr4 𝔔
    ![B0, B1, B2, B3] ![p0, p1, p2, p3] ω b K hfam hp loc 3 (fun x => x) (fun _ => rfl)
    (fun q => ![none, Y1 q, Y2 q, some (Y3 q), none]) hZ hpZ
  obtain ⟨b', hF⟩ := hSep i 3 D hi hD0 fun q y y' hy hy' => hYD q y y' hy hy'
  have hp4 : ∏ i, ![B0, B1, B2, B3] i = B0 * B1 * B2 * B3 := by
    rw [Fin.prod_univ_four]; rfl
  refine ⟨⟨b', hF.recast ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)⟩, fun Φ A0 A1 A2 hΦ hA0 hA1 hA2 => ?_⟩
  · rw [hp4]
  · simp [Fin.sum_univ_four]
  · let Kop : Q → Fin 4 → CL := fun q i => match i with
      | 0 => A0 | 1 => A1 | 2 => A2 | 3 => K3 q Φ
    have hK : ∀ q (i : Fin 4), IsWalkExpansion (fun x Φ => if loc i x = none ∨ loc i x = some q then
        K i x Φ else 0) Φ (Kop q i) := by
      intro q i
      fin_cases i
      exacts [exp_global hA0 q, exp_global hA1 q, exp_global hA2 q, exp_single K3 Φ q]
    have h := hE Φ Kop hΦ hK
    rw [show (∑ q, (chainComp 4 (fun _ => Fine → Mat) (restA (fun _ => restCLM S N)
        ((fun q => ![none, Y1 q, Y2 q, some (Y3 q), none]) q)) (Kop q)).comp (KZ q Φ)) =
        ∑ q, (A0.comp
          ((restA (fun _ => restCLM S N) ![none, Y1 q, Y2 q, some (Y3 q), none] 1).comp (A1.comp
            ((restA (fun _ => restCLM S N) ![none, Y1 q, Y2 q, some (Y3 q), none] 2).comp (A2.comp
              ((restCLM S N (⋃ y ∈ Y3 q, (blockOf y : Set Fine))).comp (K3 q Φ))))))).comp (KZ q Φ) from
      Finset.sum_congr rfl fun q _ => by rw [chainComp_four_s6]] at h
    exact h

end WalkFamilies
end CoreLean

end
