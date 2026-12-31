module

public import CoreLean.WilsonLoop.Core.GluedFamilyRegular

/-!
# The gauge of the glued third configuration

Core `eq:third-pair`. In the convention of `Config.gauge`, the outer gauge is
the product of the cut-off transition, the fixed real factor and the inverse
of the outer comparison gauge.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop.ZoneSetup

open Lattices Transports LatticePaths LatticeKappa Blocks WalkLocal PairConcrete

variable {C : CubeSystem} {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R]
  {D : DomainSeq C.toScales C.eM he R} {N : ℕ} {G : GaugeGroup N}
  {P : ZoneSetup D G} {B : Values N C.size}

/-- The gauge `t` in `eq:third-pair` with the inner representative over the
real centre. -/
def joinedGauge (P : ZoneSetup D G) (B : Values N C.size)
    (k w h₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (x : Site C.size) :=
  if x ∈ P.I then (k x)⁻¹
  else zoneTransition (P.exponentForm B) x * h₀ x * (w x)⁻¹

/-- The actual pair is a transform on every bond, including the bonds
crossing either end of the common annulus. -/
theorem Inputs.joined_eq_gauge (H : P.Inputs B) {W c₁ : Config N C.size}
    {k w h₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hi : EqOnBondsIn P.I c₁ (B.Wi.gauge k))
    (ho : EqOnBondsIn P.O c₁ (W.gauge w))
    (hh : EqOnBondsIn P.O B.Wo (W.gauge h₀))
    (hv : ∀ x ∈ P.E, B.v x = (k x)⁻¹ * w x * (h₀ x)⁻¹) :
    EqOnBondsIn P.X (P.joined B) (c₁.gauge (P.joinedGauge B k w h₀)) := by
  have hleft (x) (hx : x ∈ P.I) : P.joinedGauge B k w h₀ x = (k x)⁻¹ := ite_eq_left hx
  have hright (x) (hx : x ∈ P.O) : P.joinedGauge B k w h₀ x =
      zoneTransition (P.exponentForm B) x * h₀ x * (w x)⁻¹ := by
    by_cases hy : x ∈ P.I
    · obtain ⟨he,hχ⟩ := P.common x hx hy
      have eq : zoneTransition (P.exponentForm B) x = B.v x := by
        rw [zoneTransition, exponentForm, hmul, hχ, Complex.ofReal_one, one_smul,
          zoneLog, ite_eq_left he]
        exact expU_I_smul_logM (((H.close x he).2).trans_le P.chart.1)
      rw [hleft x hy, eq, hv x he]
      group
    · exact ite_eq_right hy
  intro b hb
  have hx := (mem_bondsIn.1 hb).1
  have near {Y : Finset (Site C.size)} (hy : siteNbhd {b.2} 2 ∩ P.X ⊆ Y) : b ∈ bondsIn Y :=
    mem_bondsIn.2 ⟨hy (Finset.mem_inter.2 ⟨subset_siteNbhd _ _ (Finset.mem_singleton_self _), hx⟩),
      hy (Finset.mem_inter.2 ⟨mem_siteNbhd.2 ⟨_, Finset.mem_singleton_self _, (dinf_add_unit _ _).trans (by decide)⟩, (mem_bondsIn.1 hb).2⟩)⟩
  by_cases hz : P.θ b.2 = 0
  · have hbo := near (P.nearO _ hx (by rw [hz]; norm_num))
    obtain ⟨h₁,h₂⟩ := mem_bondsIn.1 hbo
    rw [H.joined_outer b hbo, Config.gauge, hh b hbo, Config.gauge, Config.gauge,
      ho b hbo, Config.gauge, hright _ h₁, hright _ h₂]
    group
  · have hbi := near (P.nearI _ hx hz)
    obtain ⟨h₁,h₂⟩ := mem_bondsIn.1 hbi
    rw [P.joined_inner B b hbi, Config.gauge, hi b hbi, Config.gauge, hleft _ h₁, hleft _ h₂]
    group

end CoreLean.WilsonLoop.ZoneSetup
