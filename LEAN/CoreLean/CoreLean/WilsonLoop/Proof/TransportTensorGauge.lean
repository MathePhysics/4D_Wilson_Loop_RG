module

public import CoreLean.WilsonLoop.Core.CovariantInsertion
public import CoreLean.WilsonLoop.Lattice.ComplexTransport

/-!
# Gauge covariance of the transports at complex configurations and of their tensors

A `G`-valued gauge transformation `v` acts on a representative `(U, B¹, …, Bᵐ)` of the configuration
`e^{iB¹}⋯e^{iBᵐ}U` by `U ↦ U^v` and `Bʲ ↦ R(v)Bʲ`, `(R(v)B)(b) = v(b₋) B(b) v(b₋)⁻¹`.  The
transport of a representation `π` along a path from `x` to `y` is then multiplied by `π(v(x))` on
the left and by `π(v(y))⁻¹` on the right, and a tensor of transports along arcs of closed loops
is conjugated factor by factor at the endpoints of the arcs.  This is the law
[WL] `eq:covariance-law` for the transports, used in the proof of `lem:new-insertions`
("Covariance").

## Main statements

* `UnitaryRep.linkTransportC_gauge`, `UnitaryRep.linkTransportCInv_gauge`,
  `UnitaryRep.bondTransportC_gauge`: the law on a positive bond, on its reverse, and on any bond.
* `UnitaryRep.transportC_gauge`: the law along a path.
* `UnitaryRep.tprod_transportC_gauge`: the law for a tensor of transports over arcs of closed loops.

## Implementation notes

* The moves have values in `𝔤^c` on the bonds of the path only, where `π_c(e^{iX})` is equivariant
  (`UnitaryRep.complexExp_Ad`).
* The arcs of the tensor may overlap: the law concerns each factor by itself.
* The gauge transformations have values in `G`, and act on a given representative
  `(U, B¹, …, Bᵐ)`.  Nothing is said about other representatives of the same configuration.

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `eq:covariance-law`, `lem:word-expansion`,
  `def:groups-of-step`, `lem:new-insertions`.
-/

@[expose] public section

open PiTensorProduct

open scoped TensorProduct Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.UnitaryRep

variable {N n : ℕ} {G : GaugeGroup N}

section Path

variable {d : ℕ} (π : UnitaryRep G d) (hG : G.LieInput) (U : GField G n) {Bs : List (Form1 N n)}
  (v : GaugeTransform G.carrier n)

/-- **Covariance of the transport along a positive bond** `(μ, x)`: at `U^v` and the moves
`R(v)Bʲ` it is `π(v(x)) π_c(𝐔(μ,x)) π(v(x + e_μ))⁻¹` ([WL] `eq:covariance-law`). -/
theorem linkTransportC_gauge {μ : Fin 4} {x : Site n} (hBs : ∀ B ∈ Bs, B μ x ∈ G.lieC) :
    π.linkTransportC hG (v • U) (Bs.map fun B μ x ↦ Ad (v x) (B μ x)) μ x =
      (π.toGL (v x) : Matrix (Fin d) (Fin d) ℂ) * π.linkTransportC hG U Bs μ x *
        (↑(π.toGL (v (x + unit n μ)))⁻¹ : Matrix (Fin d) (Fin d) ℂ) := by
  induction Bs with
  | nil =>
    simp only [linkTransportC, List.map_nil, List.prod_nil, one_mul, ← coe_toGL]
    simp only [GaugeTransform.smul_apply, map_mul, map_inv, Units.val_mul]
  | cons B Bs ih =>
    have ih := ih fun B hB ↦ hBs B (List.mem_cons_of_mem _ hB)
    simp only [linkTransportC, List.map_cons, List.prod_cons, mul_assoc] at ih ⊢
    rw [ih, π.complexExp_Ad hG (v x) (hBs B List.mem_cons_self)]
    simp only [Ad, mul_assoc, Units.inv_mul_cancel_left]

/-- **Covariance of the transport along the reverse of a positive bond** `(μ, x)`: at `U^v` and
the moves `R(v)Bʲ` it is `π(v(x + e_μ)) π_c(𝐔(μ,x))⁻¹ π(v(x))⁻¹`, the inverse of
`UnitaryRep.linkTransportC_gauge`. -/
theorem linkTransportCInv_gauge {μ : Fin 4} {x : Site n} (hBs : ∀ B ∈ Bs, B μ x ∈ G.lieC) :
    π.linkTransportCInv hG (v • U) (Bs.map fun B μ x ↦ Ad (v x) (B μ x)) μ x =
      (π.toGL (v (x + unit n μ)) : Matrix (Fin d) (Fin d) ℂ) * π.linkTransportCInv hG U Bs μ x *
        (↑(π.toGL (v x))⁻¹ : Matrix (Fin d) (Fin d) ℂ) := by
  refine left_inv_eq_right_inv (π.linkTransportCInv_mul hG _ _ μ x) ?_
  rw [π.linkTransportC_gauge hG U v hBs]
  simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [← mul_assoc (π.linkTransportC hG U Bs μ x), linkTransportC_mul_inv, one_mul, Units.mul_inv]

/-- **Covariance of the transport along a bond** `b` ([WL] `eq:covariance-law`,
`𝐔^v(b) = v(b₋) 𝐔(b) v(b₊)⁻¹`), for moves with values in `𝔤^c` at the positive bond carrying
`b`. -/
theorem bondTransportC_gauge {b : Bond n}
    (hBs : ∀ B ∈ Bs, B b.posCoord.1 b.posCoord.2 ∈ G.lieC) :
    π.bondTransportC hG (v • U) (Bs.map fun B μ x ↦ Ad (v x) (B μ x)) b =
      (π.toGL (v b.site) : Matrix (Fin d) (Fin d) ℂ) * π.bondTransportC hG U Bs b *
        (↑(π.toGL (v b.plus))⁻¹ : Matrix (Fin d) (Fin d) ℂ) := by
  obtain ⟨x, μ, _ | _⟩ := b
  · simpa [bondTransportC, Bond.plus] using π.linkTransportCInv_gauge hG U v hBs
  · simpa [bondTransportC, Bond.plus] using π.linkTransportC_gauge hG U v hBs

/-- **Covariance of the transport along a path** `γ` from `x` to `y` ([WL] `eq:covariance-law`):
`π_c(𝐔^v(γ)) = π(v(x)) π_c(𝐔(γ)) π(v(y))⁻¹`, for moves with values in `𝔤^c` on the bonds of
`γ`. -/
theorem transportC_gauge {x y : Site n} {γ : List (Bond n)} (hγ : IsPathFromTo x γ y)
    (hBs : ∀ b ∈ γ, ∀ B ∈ Bs, B b.posCoord.1 b.posCoord.2 ∈ G.lieC) :
    π.transportC hG (v • U) (Bs.map fun B μ x ↦ Ad (v x) (B μ x)) γ =
      (π.toGL (v x) : Matrix (Fin d) (Fin d) ℂ) * π.transportC hG U Bs γ *
        (↑(π.toGL (v y))⁻¹ : Matrix (Fin d) (Fin d) ℂ) := by
  rw [transportC, List.map_congr_left fun b hb ↦ π.bondTransportC_gauge hG U v (hBs b hb)]
  exact hγ.prod_map_units_mul_mul_inv (fun z ↦ π.toGL (v z)) _

end Path

/-- **Covariance of a tensor of transports** ([WL] `eq:covariance-law`: "for a group with several
intervals each factor of the tensor is transformed in this way"; the transports in the proof of
`lem:new-insertions`): for arcs of closed loops and moves with values in `𝔤^c` on the bonds of
the arcs, the tensor of the transports at `U^v` and the moves `R(v)Bʲ` is the conjugate of the
tensor at `U` and `Bʲ` by the units `π_i(v(·))` at the endpoints of the arcs (`insertionConj`). -/
theorem tprod_transportC_gauge {κ : Type*} {γ : κ → List (Bond n)} {d : κ → ℕ}
    (π : ∀ i, UnitaryRep G (d i)) (hG : G.LieInput) (S : Finset (Σ i, CyclicArc (γ i).length))
    (U : GField G n) (Bs : List (Form1 N n)) (v : GaugeTransform G.carrier n)
    (hγ : ∀ i, ∃ x, IsPathFromTo x (γ i) x)
    (hBs : ∀ I ∈ S, ∀ b ∈ CyclicArc.elems (γ I.1) I.2, ∀ B ∈ Bs,
      B b.posCoord.1 b.posCoord.2 ∈ G.lieC) :
    (⨂ₜ[ℂ] I : S, (π I.1.1).transportC hG (v • U)
      (Bs.map fun B μ x ↦ Ad (v x) (B μ x)) (CyclicArc.elems (γ I.1.1) I.1.2)) =
      insertionConj ℂ γ (v.repUnits fun c ↦ (π c).toGL) S
        (⨂ₜ[ℂ] I : S, (π I.1.1).transportC hG U Bs (CyclicArc.elems (γ I.1.1) I.1.2)) := by
  rw [unitsConjL_tprod]
  congr 1
  funext I
  obtain ⟨x, hx⟩ := hγ I.1.1
  exact (π I.1.1).transportC_gauge hG U v (CyclicArc.isPathFromTo_elems hx) (hBs I.1 I.2)

end CoreLean.WilsonLoop.UnitaryRep
