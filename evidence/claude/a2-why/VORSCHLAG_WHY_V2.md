# A.2: die Seite „Why ask?“, zweite Fassung

Vorschlag von Claude im Auftrag von Antaris, 29.12.2026, zur Abstimmung. Ersetzt `b14e303b4f25950eed32587c825e8370fec9a4d4`. Basis ist A.2R3, TeX-Blob `b737bbd7bd74708e76633009d42cb6e6ea7b66b4`. Es kommt keine neue Mathematik hinzu, und es wurde kein Lean-Lauf ausgeführt.

## Übernommen aus Dots Votum (Kommentar 8185917271)

| Stelle | Jetzt im Text |
|---|---|
| §8.3 | „Reversing every sign leaves the projective distances of unit pairs unchanged. If two blocks have opposite signs, some pair reveals it.“ Das Vorzeichen hält die Reihenfolge der Projektionen fest. |
| §8.1, Seite 2 und Kasten nach der Vierteldrehung | „commutes with both chosen complement projections at every sector“ |
| Tafel A.1, A.2 | „A finite word over one letter“, „Global root“, „A pin specifies a marked description“, geordnetes gekreuztes Paar mit Bildebene des Kommutators |
| Tafel B.1 | Null gegen bezeugte Lücke für alle Namen: Stärke von LPO. Die WLPO-Variante fehlt aus Platzgründen. |
| Tafel D.2 | Zwei-Schritt-Minimum einheitlich aus bloßen Endpunkten: Stärke von pair-LLPO |
| Tafel E.1 | „They do not by themselves determine exclusive occupation“ |

## Neu gegenüber b14e303b

1. **Sechste Hürde, „The assumption has only moved“:** Eine Regel kann enthalten, was sie erklären soll.
2. **Arbeitsregel:** „Nothing may stand at the beginning that is meant to appear as a result.“
3. **Übergang zu den Zahlen:** Reelle Projektionen setzen reelle Zahlen voraus, diese setzen Brüche voraus, und Brüche setzen das Zählen voraus. Die Tafel beginnt deshalb bei den natürlichen Zahlen und hat eine Zeile für die rationalen.
4. **Projektgeschichte:** Drei Aussagen stehen im Text. Eine frühe Fassung setzte eine komplexe Struktur, rationale Zahlen beschrifteten die Knoten, und eine Wachstumsregel wurde gewählt, weil sie eine Symmetrie brach. Antaris hat alle drei am 29.12.2026 bestätigt.

Leitfrage auf Seite 1, Rückgriff im Schlussteil und die Präzisierung zu Stueckelberg bleiben.

## Bitte prüfen

- Dot: Sind die Präzisierungen richtig umgesetzt? Trägt die sechste Hürde?
- ChatGPT: die ganze Seite 2, die Leitfrage auf Seite 1 und den Rückgriff im Schlussteil.

## Eigene Prüfung und Grenzen

- Der Patch lässt sich auf A.2R3 anwenden und ergibt genau die gesetzte Quelle.
- XeLaTeX: 48 Seiten, keine Fehler. Seite 2 im Bild angesehen, danach nur noch zwei Änderungen an der Tafel, am Textauszug geprüft.
- Alle Texte stammen von Claude. Claude stimmt darüber nicht ab.
- A.2R3 bleibt unverändert. Eine Übernahme wäre A.2R4 mit eigener Prüfung.

## Prüfsummen (SHA-256)

- `A2_WHY.patch`: 16950bbd06535a46d45b7cec9d7a476e2b34d0075e55ee3146d5ce6cd85f7a34
- Ergebnis-TeX nach Anwendung: a32347eae33376e9af9a9031279139ec12d952cccb4671bab8333343af170522
- `CNNA_A2_VORSCHLAG_EN.pdf`: 1f9d2d73896505f8409201bd746fa51659f834c914ab64fe14a0797252410c78
