import Mathlib

variable {V : Type*}

def DavilaDamageRatiosTarget.Move
    (G : SimpleGraph V) (u v : V) : Prop :=
  u = v ∨ G.Adj u v

/-- A rule specifies legal pursuer moves and supplies one at every position. -/
structure DavilaDamageRatiosTarget.PursuitRule (V : Type*) where
  legal : V → V → V → Prop
  total : ∀ c r, ∃ d, legal c r d

def DavilaDamageRatiosTarget.ordinary (G : SimpleGraph V) :
    DavilaDamageRatiosTarget.PursuitRule V where
  legal c _ d := DavilaDamageRatiosTarget.Move G c d
  total c _ := ⟨c, Or.inl rfl⟩

/-- At coincidence the capture is immediate. At distinct vertices the zombie must
take an edge that decreases the distance by one. -/
def DavilaDamageRatiosTarget.zombie
    (G : SimpleGraph V) (hG : G.Connected) :
    DavilaDamageRatiosTarget.PursuitRule V where
  legal c r d :=
    (c = r ∧ d = r) ∨ (c ≠ r ∧ G.Adj c d ∧ G.dist d r = G.dist c r - 1)
  total c r := by
    by_cases h : c = r
    · exact ⟨r, Or.inl ⟨h, rfl⟩⟩
    obtain ⟨p, hp⟩ := (hG c r).exists_walk_length_eq_dist
    cases p with
    | nil => exact (h rfl).elim
    | cons e q =>
      refine ⟨_, Or.inr ⟨h, e, ?_⟩⟩
      have hq := G.dist_le q
      have ht := e.reachable.dist_triangle_left r
      have he : G.dist _ _ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr e
      simp only [SimpleGraph.Walk.length_cons] at hp
      omega

structure DavilaDamageRatiosTarget.Position (V : Type*) where
  pursuer : V
  robber : V

/-- Previous round starts in reverse order, followed separately by the current
position. Consecutive positions record both moves of each completed round. -/
structure DavilaDamageRatiosTarget.CopStrategy
    (P : DavilaDamageRatiosTarget.PursuitRule V) where
  start : V
  turn : List (DavilaDamageRatiosTarget.Position V) →
    (p : DavilaDamageRatiosTarget.Position V) →
    {d // P.legal p.pursuer p.robber d}

structure DavilaDamageRatiosTarget.RobberStrategy (G : SimpleGraph V) where
  start : V → V
  turn : List (DavilaDamageRatiosTarget.Position V) →
    (p : DavilaDamageRatiosTarget.Position V) → V →
    {s // DavilaDamageRatiosTarget.Move G p.robber s}

abbrev DavilaDamageRatiosTarget.History (V : Type*) :=
  DavilaDamageRatiosTarget.Position V ×
    List (DavilaDamageRatiosTarget.Position V)

/-- A captured play stays terminal. A successful round appends the previous
position to the history only after the robber completes a legal move. -/
noncomputable def DavilaDamageRatiosTarget.play
    {P : DavilaDamageRatiosTarget.PursuitRule V} {G : SimpleGraph V}
    (C : DavilaDamageRatiosTarget.CopStrategy P)
    (R : DavilaDamageRatiosTarget.RobberStrategy G) :
    ℕ → Option (DavilaDamageRatiosTarget.History V)
  | 0 => some (⟨C.start, R.start C.start⟩, [])
  | n + 1 => by
    classical
    exact (DavilaDamageRatiosTarget.play C R n).bind fun (p, past) =>
      let d := (C.turn past p).val
      if d = p.robber then none
      else some (⟨d, (R.turn past p d).val⟩, p :: past)

/-- All scored departure vertices on the play, including plays of infinite duration. -/
noncomputable def DavilaDamageRatiosTarget.damaged [Fintype V]
    {P : DavilaDamageRatiosTarget.PursuitRule V} {G : SimpleGraph V}
    (C : DavilaDamageRatiosTarget.CopStrategy P)
    (R : DavilaDamageRatiosTarget.RobberStrategy G) : Finset V := by
  classical
  exact Finset.univ.filter fun v =>
    ∃ n p q, DavilaDamageRatiosTarget.play C R n = some p ∧
      DavilaDamageRatiosTarget.play C R (n + 1) = some q ∧ p.1.robber = v

def DavilaDamageRatiosTarget.CanBound [Fintype V]
    (G : SimpleGraph V) (P : DavilaDamageRatiosTarget.PursuitRule V) (k : ℕ) : Prop :=
  ∃ C : DavilaDamageRatiosTarget.CopStrategy P,
    ∀ R : DavilaDamageRatiosTarget.RobberStrategy G,
      (DavilaDamageRatiosTarget.damaged C R).card ≤ k

theorem DavilaDamageRatiosTarget.canBound_card [Fintype V]
    (G : SimpleGraph V) (P : DavilaDamageRatiosTarget.PursuitRule V) (v : V) :
    DavilaDamageRatiosTarget.CanBound G P (Fintype.card V) := by
  classical
  refine ⟨⟨v, fun _ p => ⟨(P.total p.pursuer p.robber).choose,
    (P.total p.pursuer p.robber).choose_spec⟩⟩, fun R => ?_⟩
  exact Finset.card_le_univ _

/-- The least uniform bound that a pursuer strategy can guarantee. -/
noncomputable def DavilaDamageRatiosTarget.damageNumber [Fintype V]
    (G : SimpleGraph V) (P : DavilaDamageRatiosTarget.PursuitRule V)
    [Nonempty V] : ℕ := by
  classical
  exact Nat.find ⟨Fintype.card V,
    DavilaDamageRatiosTarget.canBound_card G P (Classical.choice ‹Nonempty V›)⟩

noncomputable def DavilaDamageRatiosTarget.dmg [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : ℕ :=
  DavilaDamageRatiosTarget.damageNumber G
    (DavilaDamageRatiosTarget.ordinary G)

noncomputable def DavilaDamageRatiosTarget.zdmg [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hG : G.Connected) : ℕ :=
  DavilaDamageRatiosTarget.damageNumber G
    (DavilaDamageRatiosTarget.zombie G hG)

/-- The graph has no induced star with `r` leaves. Adjacency to the center
makes each leaf distinct from the center. The embedding makes the leaves distinct. -/
def DavilaDamageRatiosTarget.InducedStarFree (G : SimpleGraph V) (r : ℕ) : Prop :=
  ¬ ∃ (center : V) (leaves : Fin r ↪ V),
    (∀ i, G.Adj center (leaves i)) ∧
      (∀ i j, i ≠ j → ¬ G.Adj (leaves i) (leaves j))

/-- Davila's Problem 23 has infinite supremum for every `r ≥ 3`.
With positive ordinary damage, exceeding every natural multiplier
is equivalent to unboundedness of the ratio. -/
def wishpool_target_prop : Prop :=
  ∀ (r : ℕ), 3 ≤ r → ∀ (B : ℕ),
    ∃ (n : ℕ) (G : SimpleGraph (Fin (n + 1))) (hG : G.Connected),
      DavilaDamageRatiosTarget.InducedStarFree G r ∧
      0 < DavilaDamageRatiosTarget.dmg G ∧
      B * DavilaDamageRatiosTarget.dmg G < DavilaDamageRatiosTarget.zdmg G hG
