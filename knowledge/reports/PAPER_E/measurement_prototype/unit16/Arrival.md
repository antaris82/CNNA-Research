# A reversible contact fed by the H17 source

Import `Unit16AOnline`. All results below are in `CNNA.PaperEUnit.Arrival`.
The development uses the H17 source, path buffer, ballistic transport, capture and lateral shift. The modified experiment replaces the H17 detector benches by a coherent transfer and an archive. It has no second prepared signal train.

## Input and contact

Let \(f_j\) be the two **signed** amplitudes emitted at step \(j\). Let \(d_+,d_-\) denote the two H17 transport delays. In the existing receiver, the two stored samples of a given emission are available together at
\[
 t_j=1+d_++d_-+j
\]
by reading the two fixed output modes at ages \(d_-,d_+\), respectively. This is a chosen delay compensation. The model supplies separate propagation times. Simultaneous physical access to distant memories would require its own transport model.

- `Unit16ARead.collected` uses `signed_history` and `flown`. Here and below a filename before a theorem identifies its module.
- `Unit16ALive.live_operated` applies one contact to the original H17 wire while its receiver is active, \(t_j\leq\texttt{reserve}\). The altered repeated evolution below uses no freeze command.

Write \(Lx\) for those two mode coefficients and \(L^*v\) for their synthesis. The two bank sectors use the H17 ready direction \(R\) with \(\langle R,R\rangle=2\). Equip the field and the two sectors with weights \(1,1/2,1/2\), respectively. For \(c_i=\langle R,y_i\rangle/2\), set \(v=Lx-c\) and apply
\[
 (x,y_1,y_2)\longmapsto
 (x-L^*v, y_1+v_1R, y_2+v_2R).
\]
This exchange and the relative normalization are design choices. The map is a self-adjoint real isometry and an involution even for occupied sectors. Acting on both components of the existing complex representation gives a complex unitary. With initially zero sectors, the field loses exactly \(\|Lx\|^2\), both sampled coefficients vanish and the orthogonal complement is unchanged. The ready direction specifies a mode. The entering bank carries zero initial excitation.

- `Unit16AReal`, `Unit16AGate`, `Unit16AComplex`, `Unit16AChain` prove the geometry and composition with any bank operator equipped with an `Iso` proof.
- `Unit16ADrain`, `Unit16AArrive` prove the field debit, including cross terms, and the exact bank state. The factor \(1/2\) gives unit cost per squared coefficient, so the two sectors cannot double the input energy.

## One evolving receiver

`Unit16AAutonomous.tick` advances the H17 driver, buffer and loss field, propagates and captures one sample, applies the exchange and a fixed bank operation, then archives the outgoing bank state. The next step uses the **depleted** field. `experiment` iterates this map with the original driver initialization, dark field and empty archive. The reference H17 solution only enters the proof of `factored`.

- `Unit16AShift`, `Unit16AHistory`, `Unit16AFeedback` prove that earlier subtractions shift strictly past the sampling ages. They never corrupt later transfers. `Unit16ALedger.clear` shows they leave every transported cell unchanged before the next injection.
- `Unit16ALedger.ledger` equates the remaining field pairing plus the accumulated half-weighted archive pairing with the input pairing, for two arbitrary input histories under the same bank isometry.
- `Unit16AArchive.faithful` gives the stronger equality, with \(D=d_++d_-\) and \(z^f_t\) the output of processing row \(t\) of the receiver clock,
  \[
   \frac12\sum_{t<D+n}\operatorname{Re}\langle z^f_t,z^h_t\rangle
    =\sum_{j<n} f_j\cdot h_j.
  \]
  The first \(D\) rows carry zero weight.
- `Unit16ABalance.closed` gives the full source, path, loss, field and archive energy along the autonomous trajectory under the original source gain bound and bank isometry. `drained_at_end` proves that the receiving field vanishes by \(D+\texttt{endAt}\).
- `Unit16ARecord.retained` identifies the archived state for emission \(j\) at every age. `recovered` reconstructs the signed pair given the whole stored state and the inverse bank operator.

The archive uses one fresh zero-input slot per step, including silent steps, with no bound on its capacity. Retention uses list insertion. The proof of unitarity covers the contact and its bank composition. The complete trajectory has a proved energy balance, without a proof of unitarity of the entire source and growing archive. Feedback here means removal from the receiving field. No action on the emitting source, external pump, physical click, collapse or irreversible amplification is inferred.

## Expansion at write time

`Unit16AOnline.onlineTick` has a single archive of a chosen fixed bank depth. Each tick immediately writes \(V y\), where \(y\) is the contact output and \(V\) is the same expansion on every step. No archive of unexpanded states exists in this trajectory. `online_map` proves that its entire list agrees with mapping \(V\) over the reference archive. `online_recorded` identifies the entry for each actual emission. These two equalities hold for any fixed map.

The additional hypothesis \(\langle Vx,Vy\rangle=\langle x,y\rangle\) gives `online_form`. Together with the bank isometry it yields `online_pair` even for distinct source machines on the same receiver, and `online_all_rows` after delay compensation. With the original H17 gain bound, `online_closed` proves the same total energy along the enlarged trajectory. The expansion can increase the number of correlated readouts under this hypothesis. The energy counted here is the half-weighted form of the whole enlarged bank, so summing the readings of overlapping projections is not an energy accounting method.
