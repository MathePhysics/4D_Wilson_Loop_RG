import CoreLean.BlockPartition
import CoreLean.WideClassCover
import CoreLean.WilsonLoop.Lattice.ConfigCast

/-!
# Additions to upstream's lattice model of the sequences of domains

Lemmas in upstream's namespace `CoreLean.Blocks` (`CoreLean/BlockLattice.lean`,
`CoreLean/BlockPartition.lean`) which upstream does not state and which our bridge to
`CoreLean.Blocks.DomSeq` uses.  They are kept together so that they can be offered upstream (to
`BlockPartition.lean`).  The file depends on our folder only through `Lattice/ConfigCast.lean`
(the transport `CoreLean.Site.cast` of a site along an equality of sizes, used by
`CoreLean.Blocks.DomSeq.mem_cast_Ω`), itself an addition to upstream's namespaces.

## Main results

* `CoreLean.Blocks.inLat_cen`: the point `cen L j x` whose cell contains `x` is a point of
  `T^{(j)}` (`def:lattices`(ii), (iii)).
* `CoreLean.Blocks.cen_eq_self_iff`: a fine point is the centre of its cell of scale `j` if and
  only if it is a point of `T^{(j)}`.
* `CoreLean.Blocks.DomSeq.mem_B`: the determining set `𝐁` (`def:sequence`, `eq:layers`) consists
  of the points `y ∈ T^{(j(y))}`.
* `CoreLean.Blocks.DomSeq.cast`: a sequence of domains of the fine lattice transported along an
  equality of sizes, with its projections (`cast_L`, `cast_k`, `cast_mT`, `cast_RM`) and domains
  (`mem_cast_Ω`); `CoreLean.Blocks.DomSeq.ext`: a sequence is determined by `L`, `k`, `m_𝕋`, its
  domains and `RM`.
* `CoreLean.Blocks.DomSeq.RegWide.of_two_true`: the regularity on the wide class to the second
  order (`def:regular-pairs`(ii)) implies the regularity to the first order.
-/

open Finset

namespace CoreLean

namespace Blocks

variable {N : ℕ} [NeZero N]

/-- The point `cen L j x` of the cell of scale `j` containing `x` is a point of `T^{(j)}`
(Core, `def:lattices`(ii), (iii)). -/
theorem inLat_cen (L j : ℕ) (x : Pt N) : InLat L j (cen L j x) :=
  fun ν => cen1_isMul j (x ν)

/-- A fine point is the centre of its cell of scale `j` if and only if it is a point of `T^{(j)}`
(Core, `def:lattices`(ii), (iii)). -/
theorem cen_eq_self_iff {L j : ℕ} (hL : Odd L) (hj : L ^ j ∣ N) {x : Pt N} :
    cen L j x = x ↔ InLat L j x :=
  ⟨fun h => h ▸ inLat_cen L j x, fun h => funext fun ν =>
    (eq_cen1 hL hj (h ν) (by rw [sub_self, cd_zero]; exact Nat.zero_le _)).symm⟩

namespace DomSeq

/-- A point lies in the determining set `𝐁 = ⨆_j Γ_j` of a sequence of domains if and only if it
is a point of `T^{(j)}` for its scale `j` (Core, `def:sequence`, `eq:layers`). -/
theorem mem_B {T : DomSeq N} {y : Pt N} : y ∈ T.B ↔ InLat T.L (T.sc y) y := by
  simp [B]

end DomSeq

end Blocks

/-! ### Sequences of domains along an equality of sizes -/

namespace Blocks.DomSeq

variable {N N' : ℕ}

/-- Two sequences of domains of the fine lattice with the same `L`, `k`, `m_𝕋`, domains and `RM`
are equal. -/
theorem ext {D D' : DomSeq N} (hL : D.L = D'.L) (hk : D.k = D'.k) (hmT : D.mT = D'.mT)
    (hΩ : D.Ω = D'.Ω) (hRM : D.RM = D'.RM) : D = D' := by
  obtain ⟨⟩ := D
  obtain ⟨⟩ := D'
  cases hL
  cases hk
  cases hmT
  cases hΩ
  cases hRM
  rfl

/-- A sequence of domains of the fine lattice with `N` sites per side as one of the lattice with
`N' = N` sites per side. -/
def cast (h : N = N') (D : DomSeq N) : DomSeq N' := h ▸ D

@[simp]
theorem cast_L (h : N = N') (D : DomSeq N) : (D.cast h).L = D.L := by
  subst h
  rfl

@[simp]
theorem cast_k (h : N = N') (D : DomSeq N) : (D.cast h).k = D.k := by
  subst h
  rfl

@[simp]
theorem cast_mT (h : N = N') (D : DomSeq N) : (D.cast h).mT = D.mT := by
  subst h
  rfl

@[simp]
theorem cast_RM (h : N = N') (D : DomSeq N) : (D.cast h).RM = D.RM := by
  subst h
  rfl

/-- A site lies in a domain of the transported sequence if and only if the site transported back
lies in the domain of the sequence. -/
theorem mem_cast_Ω (h : N = N') (D : DomSeq N) {j : ℕ} {x : Pt N'} :
    x ∈ (D.cast h).Ω j ↔ Site.cast h.symm x ∈ D.Ω j := by
  subst h
  rfl

end Blocks.DomSeq

/-! ### The regularity on the wide class -/

namespace Blocks.DomSeq

variable {n K : ℕ} {S : DomSeq n}

/-- The regularity on the wide class to the second order (`def:regular-pairs`(ii)) implies the
regularity without the bound of the second order. -/
theorem RegWide.of_two_true {G : GaugeGroup K} {m : ℕ} {U : Config K n} {α₀ : ℝ}
    {R : Set (Pt n)} (h : S.RegWide G m U α₀ R true) (two : Bool) :
    S.RegWide G m U α₀ R two :=
  fun j hj c s hc hR ↦ (h j hj c s hc hR).imp fun _ ↦ Exists.imp fun _ ⟨h₁, h₂, h₃, h₄⟩ ↦
    ⟨h₁, h₂, h₃, fun _ ↦ h₄ rfl⟩

end Blocks.DomSeq

end CoreLean
