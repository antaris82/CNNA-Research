# Paper E · Direkter Anschluss der terminalen Ω-Reste

[ActualBorn.lean](ActualBorn.lean) importiert `BornBoth` und `HiddenFeed`. Der Anschluss an die Sechsarmrechnung ist damit geprüft. Es bleibt eine mathematische Auswertung der terminalen Bilder im Apparat. Eine physikalische Rückführung dieser Bilder in die Quelle ist nicht Teil der Dynamik.

## Allgemeiner Satz

`CNNA.PaperEActual.terminal_response` übernimmt von `CNNA.BornBoth.terminal` den Bezugsort, **einen festen** Zustand $X$, eine gegebenenfalls wechselnde Sechsarmstelle $c_b$ und eine Tiefe $m_b$ mit $m_b\to\infty$. Die Energie des Bankanteils muss gegen $t$ konvergieren und die $m_b$-te Potenz des nativen Überlebensfaktors gegen $r$. Die Rotation ist der bestehende `JointStep.rotor`.

Der Satz konstruiert gemeinsam zwei Folgen $y_b,z_b$ über `BornTerminal.Graph`. Das sind die starken Grenzvektoren der beiden endlichen Effekte am selben $X$, mit $B(y_b,z_b)=0$ für jede Breite. Man entfernt aus beiden Bildern die Bank und die ersten $m_b$ Paare über `BornBoth.residual`, erhält $u_b,v_b$ und setzt $q=rt/4$. Es folgt

$$
E(u_b),E(v_b)\to q,\qquad B(u_b,v_b)\to-q,\qquad E(u_b+v_b)\to0.
$$

Dieselben Folgen erfüllen gleichzeitig beide neuen Folgerungen. Für jedes zulässige Messwort aus Paper E, dessen Stelle, Partner, Seite und Rundenzahl mit $b$ variieren dürfen, und jede feste Kalibrierung $a$ gilt

$$
a\left(e_b(v_b)-e_b(u_b)\right)\to0.
$$

Für eine beliebige gemeinsame Referenz $x_b$ mit $E(x_b)\le K$ gilt ferner

$$
M_b(x_b,u_b)+M_b(x_b,v_b)\to0.
$$

Die Begriffe $e$ und $M$ sind in [HiddenFeed.md](HiddenFeed.md) definiert. Im ersten Grenzübergang wird dieselbe Registerseite auf beide Testvektoren angewandt. Im zweiten wird jeweils der Mischterm im A−B-Kontrast des gesamten Apparats ausgewertet.

## Nichtverschwindender Spezialfall

`quarter` nimmt `SixArm.six`, $X=\mathrm{SixArm.prepare}(1,0)$ bei bereiter Bank und leerem Speicher sowie $m_b=b+2$. `SixArm.prepared` liefert die Bankenergie eins. `EarlyInlet.fast_deep`, `EarlyInlet.fast_gain` und `BornEscape.short_survival` liefern die Tiefenbedingung und den Grenzwert $r=1$. Damit ist $q=1/4>0$ aus der Dynamik bestimmt. Die Restenergie bleibt also positiv, obwohl die Summe der beiden Restvektoren in der Energienorm verschwindet.

`apparatus_response` prüft genau diese Folgen mit `PortBridge.apparatus`, Partnerindex eins und der kalibrierten Referenz $S(1,1)$. Die beiden Grenzaussagen gelten für jede Wahl der Zeitfolge. Es wird kein positiver Betrag eines einzelnen Mischterms garantiert. Die Grenzwerte allein erzeugen weder die komplementären gebrochenen Reste einer Zählbilanz noch einen binären Treffer. Die beiden Bilder stammen von verschiedenen Effekten am selben Zustand. Die Auswertung bildet keinen gemeinsamen Durchlauf mit zwei Zählern und einer physischen Rückleitung ab.

## Wiederholung

Die Importreihenfolge aus `knowledge/reports/PAPER_H/born_reduction/checks/replay.py.txt` reicht bis `BornBoth`. Wie dort ist bei identischem Quellinhalt von `JointStep` und `Phase3_0261.CL288JointStep` der erste Modulname mit der einen Importzeile `import Phase3_0261.CL288JointStep` bereitzustellen. Das vermeidet doppelte Deklarationen. Der lokale Lauf mit Lean 4.35.0 prüfte die drei Sätze und drei Definitionen auf Axiome. Nur `propext` und `Quot.sound` wurden gemeldet. Die Übersetzung mit Warnungen als Fehler sowie die Kernelwiederholung von `BornBoth`, `HiddenFeed` und `ActualBorn` waren erfolgreich.

## Test einer direkten Gutschrift

[MixedBudget.lean](MixedBudget.lean) prüft einen genau abgegrenzten Vorschlag. Bei gleichem Apparat und gleicher beliebiger Speicherzeit $n_b$ liest man A am ersten und B am zweiten Restvektor. Die beiden hypothetischen Ladungen sollen additiv und mit der unveränderten Kalibrierung der normierten CL-300-Quelle wirken. Am Referenzpunkt gilt $2G=3033/1024$.

Setze $T_b=e_{A,n_b}(u_b)+e_{B,n_b}(v_b)$. Aus der Armabschätzung und der bereits bewiesenen Annäherung im selben B-Arm folgt

$$
T_b\le E(u_b)+e_{B,n_b}(v_b)-e_{B,n_b}(u_b),\qquad
\limsup_b T_b\le\frac14.
$$

Der native Satz `shared_bound` gibt die stärkere allgemeine Form an. Für jede dyadische Toleranz gilt schließlich $T_b\le q+2^{-k}$. Im Spezialfall der vorliegenden Vorbereitung ist die normierte obere Grenze also $256/3033\approx0{,}084405$. Die Angabe des Zahlenwerts ist eine Umrechnung des Satzes. Eine untere Schranke für $T_b$ folgt daraus nicht. Die beiden einzelnen positiven Restenergien garantieren keinen Eintrag in einer bestimmten Region.

`cannot_precharge` und `actual` zeigen an den tatsächlichen terminalen Bildern in Lean bereits mit grober Toleranz $T_b/(2G)\le1/2$ für alle hinreichend großen $b$. Damit kann diese spezielle additive Gutschrift die beiden Anfangsreste mit Summe eins nicht liefern. Für das Ergebnis wird eine gemeinsame Einheit der beiden Modellversuche unterstellt. Bei einer frei nachjustierten Verstärkung, einer eigenen Eingangsdynamik, drei oder mehr Ablesungen oder einer phasensensitiven Wechselwirkung muss die Frage neu gestellt werden. Auch der gemeinsame Nullstart mit späterem komplementärem Rest ist damit weiterhin möglich.
