module

public import CoreLean.GD4

@[expose] public section

/-! # `lem:g-walks`: products of `0`-form factors followed by a factor from sources

BALABAN_CORE.tex, proof of `lem:g-walks`, "the families of the parts" (l. 9971–9984): each of (G3)–(G11) is a product of
factors of `0`-forms (global families, and families of one cube) followed by a factor from sources (`1`-forms) to
`0`-forms of the same cube (`𝒢_□`, or `𝒵^u_□` in (G9)). `prod_diag_G` forms it in two steps: the diagonal products of the
`0`-form factors (`prod_diag`, with `sourceKind` and the restrictions `restCLM` at every junction), then the last factor
(`attachG`), with the expansions of the first products cube by cube (`prod_diag_fib`). With a separation `D` of the
restriction sets of every cube, the first step has the factor `e^{-δD/4}` (and the rate `δ/4`), which the second keeps.
* `source_act_zero`, `tup2`, `tup4`, `tup5`, `tup6`, `pdgW0`, `pdgK0`, `PdgIdx`, `pdgW`, `pdgK`, `prod_diag_G`. -/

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

omit [NeZero N] in
lemma source_act_zero (u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    (sourceKind (N := N) (S := S)).act u (0 : Fine → Mat) = 0 := by
  funext x
  simp [sourceKind, Ad]

variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}

/-- A function on each of two index sets, as a dependent function over `Fin 2`. -/
def tup2 {I0 I1 : Type} {β : Type*} (f0 : I0 → β) (f1 : I1 → β) : (i : Fin 2) → (![I0, I1] : Fin 2 → Type) i → β :=
  fun i => match i with
  | 0 => f0
  | 1 => f1

/-- A function on each of four index sets, as a dependent function over `Fin 4`. -/
def tup4 {I0 I1 I2 I3 : Type} {β : Type*} (f0 : I0 → β) (f1 : I1 → β) (f2 : I2 → β) (f3 : I3 → β) :
    (i : Fin 4) → (![I0, I1, I2, I3] : Fin 4 → Type) i → β :=
  fun i => match i with
  | 0 => f0
  | 1 => f1
  | 2 => f2
  | 3 => f3

/-- A function on each of five index sets, as a dependent function over `Fin 5`. -/
def tup5 {I0 I1 I2 I3 I4 : Type} {β : Type*} (f0 : I0 → β) (f1 : I1 → β) (f2 : I2 → β) (f3 : I3 → β)
    (f4 : I4 → β) : (i : Fin 5) → (![I0, I1, I2, I3, I4] : Fin 5 → Type) i → β :=
  fun i => match i with
  | 0 => f0
  | 1 => f1
  | 2 => f2
  | 3 => f3
  | 4 => f4

/-- A function on each of six index sets, as a dependent function over `Fin 6`. -/
def tup6 {I0 I1 I2 I3 I4 I5 : Type} {β : Type*} (f0 : I0 → β) (f1 : I1 → β) (f2 : I2 → β) (f3 : I3 → β)
    (f4 : I4 → β) (f5 : I5 → β) : (i : Fin 6) → (![I0, I1, I2, I3, I4, I5] : Fin 6 → Type) i → β :=
  fun i => match i with
  | 0 => f0
  | 1 => f1
  | 2 => f2
  | 3 => f3
  | 4 => f4
  | 5 => f5

/-- The walks of the diagonal tuples (`prod_diag`). -/
abbrev pdgW0 {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {n : ℕ} (hn : 1 ≤ n) {I : Fin n → Type}
    (ω : ∀ i, I i → RWalk hD RW) {Q : Type} (loc : ∀ i, I i → Option Q) (i₀ : Fin n) (g : I i₀ → Q) :
    DiagIdx ω loc i₀ g → RWalk hD RW :=
  fun ι => tupleWalk hn (fun i => ω i (ι.1.1 i)) ι.1.2

/-- The terms of the diagonal tuples (`prod_diag`), with the restrictions `Yq` of the cube of the factor `i₀`. -/
abbrev pdgK0 {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {n : ℕ} {I : Fin n → Type} {ω : ∀ i, I i → RWalk hD RW}
    {Q : Type} {loc : ∀ i, I i → Option Q} {i₀ : Fin n} {g : I i₀ → Q} (Yq : Q → Fin (n + 1) → Option (Set (Bp S)))
    (K : ∀ i, I i → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat)) :
    DiagIdx ω loc i₀ g → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat) :=
  fun ι Φ => chainComp n (fun _ => Fine → Mat) (restA (fun _ => restCLM S N) (Yq (g (ι.1.1 i₀)))) fun i => K i (ι.1.1 i) Φ

/-- **The indices of `prod_diag_G`**: the diagonal tuples with `𝒢_□` attached. -/
abbrev PdgIdx {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {n : ℕ} (hn : 1 ≤ n) {I : Fin n → Type}
    (ω : ∀ i, I i → RWalk hD RW) {Q : Type} (loc : ∀ i, I i → Option Q) (i₀ : Fin n) (g : I i₀ → Q)
    (ωZ : Q → RWalk hD RW) : Type :=
  AttIdx (pdgW0 hn ω loc i₀ g) (fun ι => g (ι.1.1 i₀)) ωZ

/-- **The walks of `prod_diag_G`.** -/
abbrev pdgW {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {n : ℕ} (hn : 1 ≤ n) {I : Fin n → Type}
    (ω : ∀ i, I i → RWalk hD RW) {Q : Type} (loc : ∀ i, I i → Option Q) (i₀ : Fin n) (g : I i₀ → Q)
    (ωZ : Q → RWalk hD RW) : PdgIdx hn ω loc i₀ g ωZ → RWalk hD RW :=
  attW (pdgW0 hn ω loc i₀ g) (fun ι => g (ι.1.1 i₀)) ωZ

/-- **The terms of `prod_diag_G`.** -/
abbrev pdgK {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {n : ℕ} {hn : 1 ≤ n} {I : Fin n → Type}
    {ω : ∀ i, I i → RWalk hD RW} {Q : Type} {loc : ∀ i, I i → Option Q} {i₀ : Fin n} {g : I i₀ → Q}
    {ωZ : Q → RWalk hD RW} (Yq : Q → Fin (n + 1) → Option (Set (Bp S)))
    (K : ∀ i, I i → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat)) (KZ : Q → Quad S N → Forms →L[ℂ] (Fine → Mat)) :
    PdgIdx hn ω loc i₀ g ωZ → Quad S N → Forms →L[ℂ] (Fine → Mat) :=
  attK (pdgK0 (ω := ω) (loc := loc) (i₀ := i₀) (g := g) Yq K) KZ

/-- **A product of `0`-form factors followed by a factor from sources**, diagonal in the cubes of the factors of one cube
and of the last factor: a family with the constants of the two steps of `lem:walk-calculus`(ii), with the separation
factor if the restriction sets of every cube are `D` apart, and an expansion of `Σ_q A₀(q)K₀⋯K_{n-1}A_n(q)K_Z(q)`. -/
theorem prod_diag_G (G : GaugeGroup N) (hD : GridDirichlet S hM hR ΩD) (RW : ℕ) (h28 : 28 ≤ S.L)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (n : ℕ) (hn : 2 ≤ n) {δ Sc : ℝ} (hδ : 0 < δ) (hSc : 0 ≤ Sc)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 4 * Sc * Real.log S.L ≤ δ / 4 * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr2 : (S.toContSeq).r1 (1 / 4) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr4 : (S.toContSeq).r1 (1 / 4) (δ / 4) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) (Bv : Fin n → ℝ) (p : Fin n → ℤ) {I : Fin n → Type}
    (ω : ∀ i, I i → RWalk hD RW) (b : ∀ i, I i → ℝ) (K : ∀ i, I i → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat))
    (hfam : ∀ i, IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 (Bv i) (p i) δ (ω i) (b i) (K i))
    (hp : ∀ i : Fin n, 1 ≤ i.1 → |((∑ j ∈ Finset.univ.filter (fun j : Fin n => i ≤ j), p j : ℤ) : ℝ)| ≤ Sc)
    {Q : Type} [Fintype Q] (loc : ∀ i, I i → Option Q) (i₀ : Fin n) (g : I i₀ → Q)
    (hg : ∀ x, loc i₀ x = some (g x)) (Yq : Q → Fin (n + 1) → Option (Set (Bp S)))
    {ωZ : Q → RWalk hD RW} {bZ : Q → ℝ} {KZ : Q → Quad S N → Forms →L[ℂ] (Fine → Mat)} {BZ : ℝ} {pZ : ℤ}
    (hZ : IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind 𝔔 BZ pZ δ ωZ bZ KZ)
    (hpZ : |((pZ : ℤ) : ℝ)| ≤ Sc) :
    let c := (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc
    let Bc := (c * countN2 S.L RW) ^ (n - 1) * ∏ i, Bv i
    (∃ b' : PdgIdx (by omega) ω loc i₀ g ωZ → ℝ,
        IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind 𝔔
          ((S.toContSeq).c1 (1 / 4) (δ / 2) * (S.L : ℝ) ^ Sc * countN2 S.L RW * (Bc * BZ)) (∑ i, p i + pZ)
          (δ / 2 / 2) (pdgW (by omega) ω loc i₀ g ωZ) b' (pdgK Yq K KZ)) ∧
      (∀ (i k : Fin (n + 1)) (D : ℝ), i < k → 0 ≤ D →
        (∀ q y y', inOpt (Yq q i) y → inOpt (Yq q k) y' → D ≤ S.dF y.1 y'.1) →
        ∃ b' : PdgIdx (by omega) ω loc i₀ g ωZ → ℝ,
          IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind 𝔔
            ((S.toContSeq).c1 (1 / 4) (δ / 4) * (S.L : ℝ) ^ Sc * countN2 S.L RW *
              (Real.exp (-(δ * D / 4)) * Bc * BZ)) (∑ i, p i + pZ) (δ / 4 / 2) (pdgW (by omega) ω loc i₀ g ωZ)
            b' (pdgK Yq K KZ)) ∧
      ∀ (Φ : Quad S N) (Kop : Q → ∀ i : Fin n, (Fine → Mat) →L[ℂ] (Fine → Mat)), Admissible hD RW 𝔔 Set.univ Φ →
        (∀ q i, IsWalkExpansion (fun x Φ => if loc i x = none ∨ loc i x = some q then K i x Φ else 0) Φ
          (Kop q i)) →
        IsWalkExpansion (pdgK (hn := by omega) (ω := ω) (loc := loc) (i₀ := i₀) (g := g) (ωZ := ωZ) Yq K KZ) Φ
          (∑ q, (chainComp n (fun _ => Fine → Mat) (restA (fun _ => restCLM S N) (Yq q)) (Kop q)).comp (KZ q Φ)) := by
  intro c Bc
  have hY : ∀ q (l : Fin (n + 1)), (Yq q l).isSome → (sourceKind (N := N) (S := S)).RestrictsBlocks ∧
      (∀ X X' f, (sourceKind (N := N) (S := S)).rest X ((sourceKind (N := N) (S := S)).rest X' f) =
        (sourceKind (N := N) (S := S)).rest X' ((sourceKind (N := N) (S := S)).rest X f)) ∧
      ∀ X (u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ) f,
        (sourceKind (N := N) (S := S)).rest X ((sourceKind (N := N) (S := S)).act u f) =
          (sourceKind (N := N) (S := S)).act u ((sourceKind (N := N) (S := S)).rest X f) :=
    fun _ _ _ => ⟨source_restrictsBlocks, source_rest_rest, source_rest_act⟩
  have hlog1 : 4 * Sc * Real.log S.L ≤ δ * ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have : 0 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hlog2 : 4 * Sc * Real.log S.L ≤ δ / 2 * ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have : 0 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  obtain ⟨hF, hSep, -⟩ := prod_diag G hD RW h28 hsep n hn hδ hSc hr1 hlog1 (E := fun _ => Fine → Mat)
    (fun _ => sourceKind) (fun _ => restCLM S N) (fun _ X f => restCLM_eq X f) (fun _ => sourceKind_isBlockNorm)
    (fun _ u => source_act_zero u) 𝔔 Bv p ω b K hfam hp loc i₀ g hg Yq hY
  have hfib := prod_diag_fib G hD RW h28 hsep n hn hδ hSc hr1 hlog1 (E := fun _ => Fine → Mat)
    (fun _ => sourceKind) (fun _ => restCLM S N) (fun _ X f => restCLM_eq X f) (fun _ => sourceKind_isBlockNorm)
    (fun _ u => source_act_zero u) 𝔔 Bv p ω b K hfam hp loc i₀ g hg Yq hY
  have hnn1 : ∀ U f y, 0 ≤ (sourceKind1 (N := N) (S := S)).blk U f y := sourceKind1_isBlockNorm.nonneg
  obtain ⟨hF2, hE2⟩ := attachG G hD RW h28 hsep (δ := δ / 2) (by positivity) hSc hr2 hlog2 𝔔 hF
    (fun ι => g (ι.1.1 i₀)) (hZ.mono_rate hnn1 (by linarith)) hpZ
  refine ⟨⟨_, hF2.recast rfl rfl (fun _ => rfl) (fun _ _ => rfl)⟩, fun i k D hik hD0 hYD => ?_,
    fun Φ Kop hΦ hK => hE2 Φ _ hΦ (hfib Φ Kop hΦ hK)⟩
  obtain ⟨hF3, -⟩ := attachG G hD RW h28 hsep (δ := δ / 4) (by positivity) hSc hr4 hlog 𝔔
    (hSep i k D hik hD0 hYD) (fun ι => g (ι.1.1 i₀)) (hZ.mono_rate hnn1 (by linarith)) hpZ
  exact ⟨_, hF3.recast (by ring) rfl (fun _ => rfl) (fun _ _ => rfl)⟩

end WalkFamilies
end CoreLean

end
