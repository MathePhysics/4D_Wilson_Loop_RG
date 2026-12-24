module

public import CoreLean.DetPolymers
public import CoreLean.LAZGeom
public import CoreLean.GridDG38
public import CoreLean.PermCubes
public import CoreLean.LASELocal

@[expose] public section

/-! # `lem:pair-terms`(ii): the term of the determinant depends on the configuration and on the second entry only

BALABAN_CORE.tex, proof of `lem:pair-terms`, "(ii): the function of the pair": "Let `q` and `q'` be quadruples as in
(ii), let `b ∈ 𝖻^*(Λ)` with `𝗄_b ⊂ X`, and let `s` vanish outside `σ(X, b)`. By the remark after
`lem:walk-expansion-parameters` […] the terms `s_ιK_ι` of `𝓛_b(s)` which do not vanish have `X⁺(ω(ι)) ⊂ X`, so that
`X(ω(ι)) ⊂ X⁻`, where both quadruples are admissible. A bond of `X(ω(ι))` all of whose plaquettes are plaquettes of
`X(ω(ι))` is an interior bond of `X`, so that the two quadruples have the same second entry at these bonds, and
`lem:second-entry`(i) […] gives `K_ι(q) = K_ι(q')`. The series of `𝓛_b(s)` converge absolutely […], so that `𝗅_b(s)`
takes the same value at `q` and at `q'` for all these `s`, and so do the terms `𝗅_{b,σ(X,b)}`, which are formed from these
values, and `𝖤^d(X)`."

The set `X⁻` is the core's: the sites of `X` at the distance at least `a₀` from the complement of `X` in the torus
(`Xminus`). A walk with `X⁺(ω) ⊂ X` has `X(ω) ⊂ X⁻`, the set `X⁺(ω)` containing the points within `a_n ≥ a₀` of
`X(ω)` (`X_sub_Xminus`, the proof of `X_sub_Yminus` with the points of the torus in the place of the sites). The
property (i) of `lem:second-entry` is `SEProper` for the predicate `VOk` (the configuration in `G^c`, `K` a `2`-form);
the parameter of a term which does not vanish is the parameter of a walk with `X⁺(ω) ⊂ Y(σ) ⊂ X` (`Xplus_sub_Ysig`,
`Ysig_sub`), and the bonds whose six plaquettes lie in `X(ω) ⊂ X` are interior bonds of `X` (`six_interior`). The
identity holds for every parameter `t`, so that the functions `fbS` agree and the terms of `E^d(X)` agree
(`Ed_congr_second`).
The same argument with the locality of the terms (`SEProper.of_local`) gives the identity at two quadruples whose
configurations agree on the bonds of `X` only (`Ed_congr_local`).
* `Xminus`, `X_sub_Xminus`, `Lfun_congr_terms`, `Ed_congr_terms`, `Ed_congr_second`, `Ed_congr_local`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity ParamWalks JacReal JacZ ParamExp

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))} {RW : ℕ}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "E" => (SequenceIndex.LBond S → Mat)

/-- **The core's `X⁻`**: the sites of `X` at the `ℓ^∞`-distance at least `a₀` from the complement of `X` in the
torus. -/
def Xminus (S : SeqDom) (X : Set (Tor (ellT S.L S.mT))) : Set (Site (SequenceAverages.N0 S)) :=
  {x | S.ef x ∈ X ∧ ∀ y, y ∉ X → SequenceAverages.a0 S ≤ dist (S.ef x) y}

omit [NeZero N] in
/-- **`X(ω) ⊂ X⁻`** when `X⁺(ω) ⊂ X`: a point of the torus within `a₀` of `X(ω)` is within `a_n ≥ a₀` of it, hence
in `X⁺(ω) ⊂ X`. -/
lemma X_sub_Xminus {n : ℕ} {ω : RWalk hD RW} {X : Set Torus} (h : Xplus n ω ⊆ X) : ω.X ⊆ Xminus S X :=
  fun x hx => by
  refine ⟨h (X_sub_Xplus n ω hx), fun y hy => ?_⟩
  by_contra hlt
  push Not at hlt
  apply hy
  apply h
  obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp hx
  refine Set.mem_iUnion₂.mpr ⟨c, hc, Metric.mem_closedBall.2 ?_⟩
  have h1 : dist (S.ef x) (cubeC hM hR (q := c.1)) ≤ (((c.2 + 9 : ℕ) : ℝ) + 1) * sM S c.1.1 := hxc
  have h2 := a0_le_sp (S := S) n
  have h3 := dist_triangle y (S.ef x) (cubeC hM hR (q := c.1))
  rw [dist_comm] at hlt
  push_cast at h1
  linarith

variable {m n : ℕ} (hmn : m + n ≤ S.mT + S.k)

/-- **The operator with parameters `𝓛_b(s)` takes the same value at two quadruples at which the terms of the walks with
`X⁺(ω) ⊂ X` agree**, for the parameters which vanish outside `σ(X, b)`, `k_b ⊂ X`: the terms with a nonvanishing
parameter have `X⁺(ω) ⊂ Y(σ) ⊂ X`. -/
lemma Lfun_congr_terms {I : Type} {ω : I → RWalk hD RW} {K : I → Quad S N → E →L[ℂ] E} {X : Finset Torus}
    (b : SequenceIndex.LBond S) (hb : kb m n b ∈ X) {Φ Φ' : Quad S N}
    (hterm : ∀ ι, Xplus n (ω ι) ⊆ ⋃ c ∈ X, cell (piSide (S := S) m n) c → K ι Φ' = K ι Φ)
    (t : Pb hmn b → ℂ) (f : E) :
    Lfun hmn ω K b (extP hmn b (restrP (sigX hmn X b) t)) Φ' f =
      Lfun hmn ω K b (extP hmn b (restrP (sigX hmn X b) t)) Φ f := by
  unfold Lfun
  refine tsum_congr fun ι => ?_
  by_cases h0 : cellParam (cellsP hmn (cell (piSide (S := S) m n) (kb m n b)))
      (extP hmn b (restrP (sigX hmn X b) t)) (ω ι) = 0
  · rw [h0, zero_smul, zero_smul]
  rw [hterm ι ((Xplus_sub_Ysig hmn b (sigX hmn X b) t (ω ι) h0).trans (Ysig_sub hmn b hb))]

/-- **`E^d(X)` takes the same value at two quadruples at which the terms of the walks with `X⁺(ω) ⊂ X` agree.** -/
theorem Ed_congr_terms {I : Type} {ω : I → RWalk hD RW} {K : I → Quad S N → E →L[ℂ] E}
    (Sset : Finset (SequenceIndex.LBond S)) (X : Finset Torus) {Φ Φ' : Quad S N}
    (hterm : ∀ ι, Xplus n (ω ι) ⊆ ⋃ c ∈ X, cell (piSide (S := S) m n) c → K ι Φ' = K ι Φ) :
    Ed hG hmn ω K Sset X Φ' = Ed hG hmn ω K Sset X Φ := by
  unfold Ed
  congr 1
  refine Finset.sum_congr rfl fun b hb => ?_
  have hbX := (Finset.mem_filter.1 hb).2
  have hf : fbS hG hmn ω K b (sigX hmn X b) Φ' = fbS hG hmn ω K b (sigX hmn X b) Φ := by
    funext t
    unfold fbS lb
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Lfun_congr_terms hmn b hbX hterm t]
  rw [hf]

/-- **`E^d(X)` takes the same value at two quadruples with the same configuration and the same second entry at the
interior bonds of `X`, admissible on a set `W` which contains the sets `X(ω₀)` of the walks with `X⁺(ω₀) ⊂ X`** (such
as the core's `X⁻`, `X_sub_Xminus`), for a family with the property (i) of `lem:second-entry`. -/
theorem Ed_congr_second {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {Ok : Quad S N → Prop} {I : Type}
    {ω : I → RWalk hD RW} {K : I → Quad S N → E →L[ℂ] E} (hSE : GridMaps.SEProper 𝔔 Ok ω K)
    (Sset : Finset (SequenceIndex.LBond S)) (X : Finset Torus) {W : Set Fine}
    (hW : ∀ ω₁ : RWalk hD RW, Xplus n ω₁ ⊆ ⋃ c ∈ X, cell (piSide (S := S) m n) c → ω₁.X ⊆ W) {Φ Φ' : Quad S N}
    (hO : Ok Φ) (hO' : Ok Φ') (hΦ : Admissible hD RW 𝔔 W Φ) (hΦ' : Admissible hD RW 𝔔 W Φ') (hU : Φ'.U = Φ.U)
    (hJ : ∀ μ x, RetainedSmallField.IsInteriorBond S (S.ef ⁻¹' ⋃ c ∈ X, cell (piSide (S := S) m n) c) μ x →
      Φ'.J μ x = Φ.J μ x) :
    Ed hG hmn ω K Sset X Φ' = Ed hG hmn ω K Sset X Φ := by
  refine Ed_congr_terms hG hmn Sset X fun ι hX => ?_
  have hXW := hW (ω ι) hX
  have hXZ : (ω ι).X ⊆ S.ef ⁻¹' ⋃ c ∈ X, cell (piSide (S := S) m n) c := fun x hx => hX (X_sub_Xplus n (ω ι) hx)
  exact hSE ι Φ Φ' hO hO' (hΦ.mono hXW) (hΦ'.mono hXW) hU fun μ x hsix => hJ μ x (six_interior hXZ hsix)

/-- **`E^d(X)` takes the same value at two quadruples whose configurations agree on the bonds of `X` and whose second
entries agree at the interior bonds of `X`**, admissible on `W` as in `Ed_congr_second`, for a family with the
property (i) of `lem:second-entry` and the locality of `lem:walk-locality` (`SEProper.of_local`). -/
theorem Ed_congr_local {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    {Ok : Quad S N → Prop} {I : Type} {ω : I → RWalk hD RW} {K : I → Quad S N → E →L[ℂ] E}
    (hSE : GridMaps.SEProper 𝔔 Ok ω K) (hlocK : ∀ ι Φ Φ', Φ.EqOn Φ' (ω ι).X → K ι Φ = K ι Φ')
    (hloc : IsLocalDomains G 𝔔) (hOk : ∀ Φ Φ' : Quad S N, Ok Φ → Ok Φ' → Ok ⟨Φ.U, Φ'.K, Φ'.ψ, Φ'.p⟩)
    (Sset : Finset (SequenceIndex.LBond S)) (X : Finset Torus) {W : Set Fine}
    (hW : ∀ ω₁ : RWalk hD RW, Xplus n ω₁ ⊆ ⋃ c ∈ X, cell (piSide (S := S) m n) c → ω₁.X ⊆ W) {Φ Φ' : Quad S N}
    (hO : Ok Φ) (hO' : Ok Φ') (hΦ : Admissible hD RW 𝔔 W Φ) (hΦ' : Admissible hD RW 𝔔 W Φ')
    (hU : ∀ ν y, y ∈ S.ef ⁻¹' ⋃ c ∈ X, cell (piSide (S := S) m n) c →
      y + unit _ ν ∈ S.ef ⁻¹' ⋃ c ∈ X, cell (piSide (S := S) m n) c → Φ'.U ν y = Φ.U ν y)
    (hJ : ∀ μ x, RetainedSmallField.IsInteriorBond S (S.ef ⁻¹' ⋃ c ∈ X, cell (piSide (S := S) m n) c) μ x →
      Φ'.J μ x = Φ.J μ x) :
    Ed hG hmn ω K Sset X Φ' = Ed hG hmn ω K Sset X Φ := by
  refine Ed_congr_terms hG hmn Sset X fun ι hX => ?_
  have hXW := hW (ω ι) hX
  have hXZ : (ω ι).X ⊆ S.ef ⁻¹' ⋃ c ∈ X, cell (piSide (S := S) m n) c := fun x hx => hX (X_sub_Xplus n (ω ι) hx)
  exact GridMaps.SEProper.of_local hSE hlocK hloc hOk ι Φ Φ' hO hO' (hΦ.mono hXW) (hΦ'.mono hXW)
    (fun ν y hy hy' => hU ν y (hXZ hy) (hXZ hy')) fun μ x hsix => hJ μ x (six_interior hXZ hsix)

end WalkFamilies
end CoreLean
