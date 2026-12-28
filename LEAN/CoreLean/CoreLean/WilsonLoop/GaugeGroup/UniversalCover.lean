module

public import CoreLean.WilsonLoop.GaugeGroup
public import CoreLean.WilsonLoop.ForMathlib.Topology.Covering.Group
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The universal cover of a gauge group, and its central kernel `Γ`

The magnetic flux sectors of the finite-volume mass gap (upstream's
`drafts/FINITE_VOLUME_MASS_GAP.tex`, [FV] §4, fv:224) are labelled by the kernel `Γ = ker π` of
the universal covering `π : G̃ → G`, a finite central subgroup of `G̃` which [FV] writes
additively.  [FV] `lem:fill` (fv:1240) also uses a faithful unitary realisation of `G̃`.

A universal cover of `G` (`GaugeGroup.UniversalCover`) is here a compact simply connected group
`G̃ ⊂ U(N')`, in a faithful unitary realisation (a `CoreLean.GaugeGroup N'`), with a continuous
surjective homomorphism `π : G̃ → G` which is a covering map.  Its kernel is discrete, central
(`G̃` is connected) and finite (`G̃` is compact): `IsCoveringMap.ker_le_center`,
`IsCoveringMap.finite_ker`.

## Main definitions

* `CoreLean.GaugeGroup.UniversalCover G`: a universal cover of `G`.
* `CoreLean.GaugeGroup.UniversalCover.Γ c`: the kernel `Γ = ker π`, an additive commutative group,
  with its inclusion `c.ι : c.Γ → G̃`.

## Main statements

* `CoreLean.GaugeGroup.UniversalCover.ι_mul_comm`: `Γ` is central in `G̃`.
* `CoreLean.GaugeGroup.UniversalCover.Γ.finite`: `Γ` is finite.
* `CoreLean.GaugeGroup.exists_universalCover` (`sorry`): a compact connected `G` with simple Lie
  algebra has a universal cover.

## Implementation notes

The cover is part of the data: [FV]'s flux sectors are stated for every universal cover
(`CoreLean.WilsonLoop.MagneticSectorsAt`), and any two are isomorphic.  Compactness of `G̃` is
part of the structure: for a compact group with semisimple Lie algebra the fundamental group is
finite (Weyl), so the universal cover is compact, and a compact Lie group has a faithful unitary
realisation (Peter–Weyl).  Neither is in Mathlib, which has covering maps (`IsCoveringMap`) and
simply connected spaces but no Lie theory of covers; the existence is the named leaf
`GaugeGroup.exists_universalCover`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace GaugeGroup

variable {N : ℕ}

/-- **A universal cover of the gauge group** `G` ([FV] §4, fv:224): a compact simply connected
group `G̃ ⊂ U(N')` in a faithful unitary realisation, with a continuous surjective homomorphism
`π : G̃ → G` which is a covering map. -/
structure UniversalCover (G : GaugeGroup N) where
  /-- The size `N'` of the faithful unitary realisation of the cover: `G̃ ⊂ U(N')`. -/
  dim : ℕ
  /-- The cover `G̃ ⊂ U(N')`. -/
  cover : GaugeGroup dim
  /-- The cover is compact. -/
  compactSpace_cover : CompactSpace cover.carrier
  /-- The cover is simply connected. -/
  simplyConnectedSpace_cover : SimplyConnectedSpace cover.carrier
  /-- The covering homomorphism `π : G̃ → G`. -/
  proj : cover.carrier →* G.carrier
  /-- `π` is a covering map (in particular continuous). -/
  isCoveringMap_proj : IsCoveringMap proj
  /-- `π` is surjective. -/
  surjective_proj : Function.Surjective proj

namespace UniversalCover

variable {G : GaugeGroup N} (c : G.UniversalCover)

attribute [instance] compactSpace_cover simplyConnectedSpace_cover

theorem continuous_proj : Continuous c.proj :=
  c.isCoveringMap_proj.continuous

/-- The kernel of `π : G̃ → G`, as a subgroup of `G̃`. -/
def kernel : Subgroup c.cover.carrier :=
  c.proj.ker

theorem mem_kernel {g : c.cover.carrier} : g ∈ c.kernel ↔ c.proj g = 1 :=
  MonoidHom.mem_ker

/-- **The kernel of `π` is central** (`G̃` is connected). -/
theorem kernel_le_center : c.kernel ≤ Subgroup.center c.cover.carrier :=
  c.isCoveringMap_proj.ker_le_center

/-- **The kernel of `π` is finite** (`G̃` is compact). -/
theorem finite_kernel : (c.kernel : Set c.cover.carrier).Finite :=
  c.isCoveringMap_proj.finite_ker

/-- **The group `Γ = ker π`** ([FV] §4, fv:224), written additively as in [FV]: the labels of the
magnetic flux sectors. -/
def Γ : Type :=
  Additive c.kernel

/-- The kernel of `π` is commutative, being central. -/
instance : IsMulCommutative c.kernel :=
  ⟨⟨fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.1 (c.kernel_le_center b.2) a)⟩⟩

instance : AddCommGroup c.Γ :=
  { (inferInstance : AddGroup (Additive c.kernel)) with
    add_comm := fun a b ↦ Additive.toMul.injective (IsMulCommutative.is_comm.comm
      (Additive.toMul a) (Additive.toMul b)) }

/-- `Γ` is finite. -/
instance Γ.finite : Finite c.Γ :=
  c.finite_kernel.to_subtype

/-- The inclusion `ι : Γ → G̃`, from the additive notation of `Γ` to the multiplication of `G̃`. -/
def ι (γ : c.Γ) : c.cover.carrier :=
  ((Additive.toMul γ : c.kernel) : c.cover.carrier)

@[simp]
theorem ι_zero : c.ι 0 = 1 :=
  rfl

@[simp]
theorem ι_add (a b : c.Γ) : c.ι (a + b) = c.ι a * c.ι b :=
  rfl

@[simp]
theorem ι_neg (a : c.Γ) : c.ι (-a) = (c.ι a)⁻¹ :=
  rfl

@[simp]
theorem ι_sub (a b : c.Γ) : c.ι (a - b) = c.ι a * (c.ι b)⁻¹ := by
  rw [sub_eq_add_neg, ι_add, ι_neg]

theorem ι_injective : Function.Injective c.ι :=
  fun _ _ h ↦ Additive.toMul.injective (Subtype.ext h)

@[simp]
theorem ι_inj {a b : c.Γ} : c.ι a = c.ι b ↔ a = b :=
  c.ι_injective.eq_iff

/-- The elements of `Γ` lie over `1`. -/
@[simp]
theorem proj_ι (γ : c.Γ) : c.proj (c.ι γ) = 1 :=
  (Additive.toMul γ).2

theorem ι_mem_kernel (γ : c.Γ) : c.ι γ ∈ c.kernel :=
  (Additive.toMul γ).2

/-- The range of `ι` is the kernel of `π`. -/
theorem exists_ι_eq_iff {g : c.cover.carrier} : (∃ γ, c.ι γ = g) ↔ c.proj g = 1 :=
  ⟨fun ⟨γ, h⟩ ↦ h ▸ c.proj_ι γ, fun h ↦ ⟨Additive.ofMul ⟨g, h⟩, rfl⟩⟩

/-- **`Γ` is central in `G̃`.** -/
theorem ι_mul_comm (γ : c.Γ) (g : c.cover.carrier) : c.ι γ * g = g * c.ι γ :=
  (Subgroup.mem_center_iff.1 (c.kernel_le_center (c.ι_mem_kernel γ)) g).symm

end UniversalCover

/-- **A compact connected gauge group with simple Lie algebra has a universal cover** ([FV] §4,
fv:224, and `lem:fill`, fv:1240).  The universal cover `G̃` of the compact connected Lie group `G`
is a simply connected Lie group with a covering homomorphism onto `G`; as the Lie algebra is
semisimple, `π₁(G)` is finite (Weyl), so `G̃` is compact, and by Peter–Weyl it has a faithful
finite-dimensional unitary representation, whose image is a compact subgroup of some `U(N')`
homeomorphic to `G̃`.  Lie theory; not in Mathlib. -/
theorem exists_universalCover (G : GaugeGroup N) [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple) : Nonempty G.UniversalCover := by
  sorry

end GaugeGroup

end CoreLean
